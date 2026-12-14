import Shells

namespace CrystalPDD.Shapes

abbrev Pt := Int × Int

def dist2 (p q : Pt) : Int := (p.1-q.1)^2 + (p.2-q.2)^2

def matrix (D : List Pt) := D.map (fun p => D.map (dist2 p))

def valid (D : List Pt) : Prop :=
  D.head? = some (0,0) ∧ ∀ p ∈ D, p.2 % 14 = (4*p.1) % 14

theorem matrix_length (D : List Pt) : (matrix D).length = D.length :=
  List.length_map _

#print axioms matrix_length
end CrystalPDD.Shapes
