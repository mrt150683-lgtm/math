import ShapeDefs
import Seven

namespace CrystalPDD.Seven
open CrystalPDD.Shapes

def idx (p : Pt) : Pt := ((2*p.2-7*p.1)/3,p.1)

def admissible (D : List Pt) : Prop :=
  D.head? = some (0,0) ∧ ∀ p ∈ D, (p.1+p.2)%3 = 0

def placements (U : Int → Int → Bool) (D : List Pt) := copies U (D.map idx)

theorem idx_parity (p : Pt) (h : (p.1+p.2)%3 = 0) :
    (idx p).1%2 = (idx p).2%2 := by
  unfold idx
  dsimp only
  omega

def world (a : Pt) : Pt := (a.2, (3*a.1+7*a.2)/2)

theorem world_idx (p : Pt) (h : (p.1+p.2)%3 = 0) : world (idx p) = p := by
  apply Prod.ext <;> simp only [world, idx] <;> omega

theorem idx_world (p : Pt) (h : p.1%2 = p.2%2) : idx (world p) = p := by
  apply Prod.ext <;> simp only [world, idx] <;> omega

theorem world_add (a b : Pt) (ha : a.1%2 = a.2%2) (hb : b.1%2 = b.2%2) :
    world (a.1+b.1, a.2+b.2) =
    ((world a).1 + (world b).1, (world a).2 + (world b).2) := by
  apply Prod.ext <;> simp only [world] <;> omega

def mate (p : Pt) : Pt := (p.1,-p.2)

theorem mate_mate (p : Pt) : mate (mate p) = p := by simp [mate]

theorem matched (u v : Int) : S u v = T u (-v) := by simp [S,T]

/-- Sum the two incidences for an offset and its negative. Negating the
    second index of the centre fixes the even tests and swaps the odd tests. -/
theorem paired_directions (u v d t : Int) :
    (S (u+d) (v+t)).toNat + (S (u-d) (v-t)).toNat =
    (T (u+d) (-v+t)).toNat + (T (u-d) (-v-t)).toNat := by
  have par : (u-d)%2 = (u+d)%2 := by omega
  unfold S T
  rw [par, show -(-v+t) = v-t by omega, show -(-v-t) = v+t by omega]
  split
  · rfl
  · exact Nat.add_comm _ _

theorem idx_flip (D : List Pt) (h : admissible D) :
    (Shapes.flip D).map idx = Shapes.flip (D.map idx) := by
  simp only [Shapes.flip, List.map_map]
  apply List.map_congr_left
  intro p hp
  have := h.2 p hp
  apply Prod.ext <;> simp only [idx, Function.comp_apply] <;> omega

#print axioms idx_parity
#print axioms world_idx
#print axioms idx_world
#print axioms world_add
#print axioms mate_mate
#print axioms matched
#print axioms paired_directions
#print axioms idx_flip
end CrystalPDD.Seven
