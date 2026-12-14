// Standalone normal-play Node-Kayles on trees. Requires only Node.js.
'use strict';

// Build the whole graph using the number of children at each successive level.
function levelTree(levels) {
  const adj = [[]];
  let layer = [0];
  for (const degree of levels) {
    const next = [];
    for (const parent of layer) {
      for (let i = 0; i < degree; ++i) {
        const v = adj.length;
        adj[parent].push(v);
        adj.push([parent]);
        next.push(v);
      }
    }
    layer = next;
  }
  return adj;
}

function solver() {
  let interned = 0, solved = 0;

  // A nonempty tree is a root with a sorted list of children. Its tail
  // represents the same root with the first child omitted. The empty list
  // is a single vertex. A null tree has no vertices.
  class Tree {
    constructor(first, tail) {
      this.first = first;
      this.tail = tail;
      this.size = first ? first.size + tail.size : 1;
      this.id = ++interned;
      this.prefixes = null;
      this.cuts = null;
      this.value = undefined;
    }
  }
  const leaf = new Tree(null, null);

  // Intern each exact pair (first child, rest of list) by object identity.
  // No hashing approximation or truncation of multiplicities.
  function prepend(first, tail) {
    const map = first.prefixes ??= new Map();
    let result = map.get(tail);
    if (!result) {
      result = new Tree(first, tail);
      map.set(tail, result);
    }
    return result;
  }

  function insert(tree, child) {
    if (!child) return tree;
    const a = tree.first;
    if (!a || child.size > a.size || (child.size === a.size && child.id >= a.id)) {
      return prepend(child, tree);
    }
    return prepend(a, insert(tree.tail, child));
  }

  function omitOne(tree, child) {
    if (tree.first === child) return tree.tail;
    return prepend(tree.first, omitOne(tree.tail, child));
  }

  // Recover a component, rooted at v. 'seen' initially marks deleted vertices.
  function component(adj, v, seen = new Uint8Array(adj.length)) {
    seen[v] = 1;
    let t = leaf;
    for (const w of adj[v]) {
      if (!seen[w]) t = insert(t, component(adj, w, seen));
    }
    return t;
  }

  function graph(tree) {
    const adj = [];
    function add(t) {
      const v = adj.length;
      adj.push([]);
      for (let p = t; p.first; p = p.tail) {
        const w = add(p.first);
        adj[v].push(w);
        adj[w].push(v);
      }
      return v;
    }
    add(tree);
    return adj;
  }

  // For each vertex in a child subtree, delete its closed neighbourhood
  // in the literal adjacency list. Only the component containing vertex 0
  // can still have an edge to the parent. Save that exact component and
  // the XOR of the other, detached components.
  function childCuts(tree) {
    if (tree.cuts) return tree.cuts;
    const adj = graph(tree);
    const cuts = [];
    for (let v = 0; v < adj.length; ++v) {
      const seen = new Uint8Array(adj.length);
      seen[v] = 1;
      for (const w of adj[v]) seen[w] = 1;
      const attached = seen[0] ? null : component(adj, 0, seen);
      let detached = 0;
      for (let w = 1; w < adj.length; ++w) {
        if (!seen[w]) detached ^= grundy(component(adj, w, seen));
      }
      cuts.push({ killsParent: v === 0, attached, detached });
    }
    tree.cuts = cuts;
    return cuts;
  }

  function childXor(tree) {
    let value = 0;
    for (let p = tree; p.first; p = p.tail) value ^= grundy(p.first);
    return value;
  }

  function options(tree) {
    const counts = [];
    // Playing the root leaves precisely the subtrees rooted at grandchildren.
    let rootMove = 0;
    for (let p = tree; p.first; p = p.tail) rootMove ^= childXor(p.first);
    counts[rootMove] = 1;
    const allChildren = childXor(tree);
    let total = 1;
    for (let p = tree; p.first;) {
      const c = p.first;
      let copies = 0;
      do {
        ++copies;
        p = p.tail;
      } while (p.first === c);
      const rest = omitOne(tree, c);
      const siblings = allChildren ^ grundy(c);
      for (const cut of childCuts(c)) {
        // Playing the child itself detaches all siblings. Any deeper
        // choice keeps the parent, so reconnect the surviving component.
        const value = cut.detached ^ (cut.killsParent
          ? siblings : grundy(insert(rest, cut.attached)));
        counts[value] = (counts[value] ?? 0) + copies;
        total += copies;
      }
    }
    if (total !== tree.size) throw Error('Incorrect number of legal moves');
    return counts;
  }

  function grundy(tree) {
    if (!tree) return 0;
    if (tree.value !== undefined) return tree.value;
    const counts = options(tree);
    let mex = 0;
    while (counts[mex]) ++mex;
    tree.value = mex;
    ++solved;
    return mex;
  }

  return {
    evaluate(adj, root) {
      const tree = component(adj, root);
      if (tree.size !== adj.length) throw Error('Disconnected input');
      const value = grundy(tree);
      const counts = Array.from(options(tree), x => x ?? 0);
      return { value, counts };
    },
    stats() { return { interned, solved }; }
  };
}

function run() {
  const engine = solver();
  const handle = Number(process.argv[2] || 110);
  if (![110,119].includes(handle)) throw Error('Expected handle 110 or 119');
  console.log('Handle',handle);
  console.log('n vertices grundy option_counts_starting_at_zero');
  for (let n = 10; n <= 16; ++n) {
    const adj = levelTree([...Array(handle).fill(1), n, 1, 1, 1, 2]);
    // Breadth-first labels start at 0. Reroot at the hub for efficiency.
    const { value, counts } = engine.evaluate(adj, handle);
    console.log(n, adj.length, value, counts.join(','));
  }
  console.log(engine.stats());
}

if (require.main === module) run();
module.exports = { solver, levelTree };
