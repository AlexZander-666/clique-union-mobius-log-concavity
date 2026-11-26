import Cluster.GeometryChains

/-! The geometric h-polynomial defined by affine dimension and nonempty faces. -/
noncomputable section
namespace ClusterGraphAudit.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def exposingForm (F : NonemptyFaces G) : StrongDual ℝ (V → ℝ) :=
  (F.property.1 F.property.2).choose

theorem exposingForm_spec (F : NonemptyFaces G) :
    F.val = (exposingForm G F).toExposed (graphAssociahedron G) :=
  (F.property.1 F.property.2).choose_spec

/-- The full set of geometric faces is finite since the maximizers on the finite
vertex simplices distinguish every pair of faces. -/
instance : Finite (NonemptyFaces G) := by
  let encode (F : NonemptyFaces G) : Finset V → Finset V := maximizingVertices (exposingForm G F)
  apply Finite.of_injective encode
  intro F H he
  apply Subtype.ext
  rw [exposingForm_spec G F, exposingForm_spec G H]
  apply Set.Subset.antisymm
  · exact (graph_face_subset_iff _ _ G).mpr fun B _ ↦ (congrFun he B).le
  · exact (graph_face_subset_iff _ _ G).mpr fun B _ ↦ (congrFun he B).ge

instance : Fintype (NonemptyFaces G) := Fintype.ofFinite _

def faceDimension (F : NonemptyFaces G) : ℕ := Module.finrank ℝ (vectorSpan ℝ F.val)

/-- Formula (3.14), including the whole polytope with its own affine dimension. -/
def geometricH : Polynomial ℤ :=
  ∑ F : NonemptyFaces G, (Polynomial.X - 1) ^ faceDimension G F

end ClusterGraphAudit.Geometry
