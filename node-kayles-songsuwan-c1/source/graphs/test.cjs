'use strict';
const assert = require('node:assert/strict');
const { solver, levelTree } = require('./witness.cjs');

// Independent reference. Positions are sets of live vertices. Every move
// recurs on the entire surviving graph, even when disconnected.
function literal(adj) {
  assert(adj.length > 0 && adj.length <= 30);
  const deletion = adj.map((neighbors, v) =>
    neighbors.reduce((mask, w) => mask | (1 << w), 1 << v));
  const cache = new Map([[0, 0]]);
  function moves(mask) {
    const values = [];
    for (let v = 0; v < adj.length; ++v) {
      if (mask & (1 << v)) values.push(solve(mask & ~deletion[v]));
    }
    return values;
  }
  function solve(mask) {
    if (cache.has(mask)) return cache.get(mask);
    const options = new Set(moves(mask));
    let answer = 0;
    while (options.has(answer)) ++answer;
    cache.set(mask, answer);
    return answer;
  }
  const start = (1 << adj.length) - 1;
  const values = moves(start);
  const counts = new Array(1 + Math.max(...values)).fill(0);
  for (const v of values) ++counts[v];
  return { value: solve(start), counts };
}

const handle = Number(process.argv[2] || 110);
if (![110,119].includes(handle)) throw Error('Expected handle 110 or 119');
console.log('Handle',handle);
const engine = solver();
let graphs = 0, comparisons = 0;
function check(adj) {
  const expected = literal(adj);
  ++graphs;
  for (let r = 0; r < adj.length; ++r) {
    assert.deepEqual(engine.evaluate(adj, r), expected);
    ++comparisons;
  }
}

// Every tree admits a labelling with parents before children. This produces
// all such labellings through order 8, including many isomorphic examples.
function grow(adj) {
  check(adj);
  if (adj.length === 8) return;
  const next = adj.length;
  for (let parent = 0; parent < next; ++parent) {
    adj[parent].push(next);
    adj.push([parent]);
    grow(adj);
    adj.pop();
    adj[parent].pop();
  }
}
grow([[]]);
assert.equal(graphs, 5914);
console.log('All increasing trees through order 8:', { graphs, comparisons });

for (let h = 0; h <= 8; ++h) {
  for (let n = 1; n <= 4 && h + 1 + 6 * n <= 30; ++n) {
    check(levelTree([...Array(h).fill(1), n, 1, 1, 1, 2]));
  }
}
console.log('Including smaller instances of the family:', { graphs, comparisons });

// Inspect the large input graphs independently of their game values.
for (let n = 10; n <= 16; ++n) {
  const adj = levelTree([...Array(handle).fill(1), n, 1, 1, 1, 2]);
  const sizes = [];
  function visit(v, parent, depth) {
    sizes[depth] = (sizes[depth] ?? 0) + 1;
    const children = adj[v].filter(w => w !== parent);
    const expected = depth === handle+5 ? 0 : depth === handle+4 ? 2 : depth === handle ? n : 1;
    assert.equal(children.length, expected);
    for (const w of children) {
      assert(adj[w].includes(v));
      visit(w, v, depth + 1);
    }
  }
  visit(0, -1, 0);
  assert.deepEqual(sizes, [...Array(handle+1).fill(1), n, n, n, n, 2 * n]);
  assert.equal(adj.length, handle + 1 + 6 * n);
}
console.log('Checked branching and vertex counts on all seven full graphs.');

// Play each first move directly on the full adjacency list. Extract
// surviving components by breadth-first search, then reuse the tree engine
// only to value each component. Match all move counts, including repeats.
function firstMove(adj, v, hub) {
  const used = new Set([v, ...adj[v]]);
  let xor = 0;
  for (const start of [hub, ...adj.keys()]) {
    if (used.has(start)) continue;
    const queue = [start];
    const renumber = new Map([[start, 0]]);
    used.add(start);
    const part = [];
    for (const u of queue) {
      const neighbors = [];
      for (const w of adj[u]) {
        if (!used.has(w)) {
          used.add(w);
          renumber.set(w, queue.length);
          queue.push(w);
        }
        if (renumber.has(w)) neighbors.push(renumber.get(w));
      }
      part.push(neighbors);
    }
    xor ^= engine.evaluate(part, 0).value;
  }
  return xor;
}

let checked = 0;
for (let n = 10; n <= 16; ++n) {
  const adj = levelTree([...Array(handle).fill(1), n, 1, 1, 1, 2]);
  const { value, counts } = engine.evaluate(adj, handle);
  const tally = [];
  for (let v = 0; v < adj.length; ++v) {
    const result = firstMove(adj, v, handle);
    tally[result] = (tally[result] ?? 0) + 1;
    ++checked;
  }
  assert.deepEqual(Array.from(tally, x => x ?? 0), counts);
  assert.equal([...tally, 0].findIndex(x => !x), value);
}
console.log('Checked all first moves on the full graphs:', checked);
