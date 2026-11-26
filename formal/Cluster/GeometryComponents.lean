import Cluster.GeometryChains
import Cluster.HIdentification
import Cluster.GeometricIso

/-! Actual Minkowski sums and their exposed faces in disjoint graph components. -/

noncomputable section
open scoped Classical Pointwise BigOperators

namespace ClusterGraphAudit.Geometry

open Finset Set

section ProductSets

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]

private def localForm (u : StrongDual ℝ (∀ i, E i)) (i : ι) : StrongDual ℝ (E i) :=
  u.comp (LinearMap.single ℝ E i).toContinuousLinearMap

omit [Fintype ι] in
private theorem localForm_apply (u : StrongDual ℝ (∀ i, E i)) (i : ι) (y : E i) :
    localForm u i y = u (Pi.single i y) := rfl

private theorem sum_localForm (u : StrongDual ℝ (∀ i, E i)) (x : ∀ i, E i) :
    (∑ i, localForm u i (x i)) = u x := by
  simp only [localForm_apply, ← map_sum, LinearMap.sum_single_apply]

/-- Maximizing one linear functional on a Cartesian product amounts to maximizing
    its separate restrictions to the coordinate summands. -/
theorem exposed_pi (u : StrongDual ℝ (∀ i, E i)) (A : ∀ i, Set (E i)) :
    u.toExposed (Set.pi Set.univ A) =
      Set.pi Set.univ (fun i ↦ (localForm u i).toExposed (A i)) := by
  ext x
  constructor
  · rintro ⟨hx, hmax⟩ i _
    refine ⟨hx i (Set.mem_univ _), ?_⟩
    intro y hy
    let z := x + Pi.single i (y - x i)
    have hz : z ∈ Set.pi Set.univ A := by
      intro j _
      by_cases e : j = i
      · subst j
        change x i + Pi.single i (y - x i) i ∈ A i
        simpa [Pi.single_eq_same] using hy
      · change x j + Pi.single i (y - x i) j ∈ A j
        simpa [Pi.single_eq_of_ne e] using hx j (Set.mem_univ _)
    have h := hmax z hz
    change u (x + Pi.single i (y - x i)) ≤ u x at h
    rw [map_add, ← localForm_apply, map_sub] at h
    linarith only [h]
  · intro hx
    refine ⟨fun i hi ↦ (hx i hi).1, ?_⟩
    intro z hz
    rw [← sum_localForm u z, ← sum_localForm u x]
    exact sum_le_sum (fun i _ ↦ (hx i (Set.mem_univ _)).2 (z i) (hz i (Set.mem_univ _)))

private def assembleForm (u : ∀ i, StrongDual ℝ (E i)) : StrongDual ℝ (∀ i, E i) :=
  ∑ i, (u i).comp (ContinuousLinearMap.proj i)

private theorem localForm_assemble (u : ∀ i, StrongDual ℝ (E i)) (i : ι) :
    localForm (assembleForm u) i = u i := by
  apply ContinuousLinearMap.ext
  intro x
  rw [localForm_apply]
  simp only [assembleForm, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private abbrev ExposedFaces {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Set F) :=
  {S : Set F // IsExposed ℝ A S ∧ S.Nonempty}

private def packFaces (A : ∀ i, Set (E i)) (F : ∀ i, ExposedFaces (A i)) :
    ExposedFaces (Set.pi Set.univ A) := by
  refine ⟨Set.pi Set.univ (fun i ↦ (F i).val), ?_, ?_⟩
  · intro _
    let u (i : ι) := ((F i).property.1 (F i).property.2).choose
    refine ⟨assembleForm u, ?_⟩
    change _ = (assembleForm u).toExposed (Set.pi Set.univ A)
    rw [exposed_pi]
    congr 1
    funext i
    rw [localForm_assemble]
    exact ((F i).property.1 (F i).property.2).choose_spec
  · exact Set.univ_pi_nonempty_iff.mpr (fun i ↦ (F i).property.2)

private theorem packFaces_bijective (A : ∀ i, Set (E i)) : Function.Bijective (packFaces A) := by
  constructor
  · intro F H he
    funext i
    apply Subtype.ext
    let ev := fun x : (∀ j, E j) ↦ x i
    have h := congrArg (fun d : ExposedFaces (Set.pi Set.univ A) ↦ ev '' d.val) he
    change ev '' Set.pi Set.univ (fun j ↦ (F j).val) =
      ev '' Set.pi Set.univ (fun j ↦ (H j).val) at h
    have hf := Set.univ_pi_nonempty_iff.mpr (fun j ↦ (F j).property.2)
    have hh := Set.univ_pi_nonempty_iff.mpr (fun j ↦ (H j).property.2)
    rwa [Set.eval_image_pi (Set.mem_univ _) hf, Set.eval_image_pi (Set.mem_univ _) hh] at h
  · intro S
    obtain ⟨u, hu⟩ := S.property.1 S.property.2
    have h : S.val = Set.pi Set.univ (fun i ↦ (localForm u i).toExposed (A i)) :=
      hu.trans (exposed_pi u A)
    have hn : ∀ i, ((localForm u i).toExposed (A i)).Nonempty :=
      Set.univ_pi_nonempty_iff.mp (h ▸ S.property.2)
    refine ⟨fun i ↦ ⟨_, ContinuousLinearMap.toExposed.isExposed, hn i⟩, Subtype.ext h.symm⟩

private def productFaceEquiv (A : ∀ i, Set (E i)) :
    ExposedFaces (Set.pi Set.univ A) ≃ (∀ i, ExposedFaces (A i)) :=
  (Equiv.ofBijective (packFaces A) (packFaces_bijective A)).symm

private theorem productFaceEquiv_val (A : ∀ i, Set (E i)) (F : ExposedFaces (Set.pi Set.univ A)) :
    F.val = Set.pi Set.univ (fun i ↦ (productFaceEquiv A F i).val) :=
  (congrArg Subtype.val ((productFaceEquiv A).left_inv F)).symm

omit [∀ i, FiniteDimensional ℝ (E i)] in
private theorem span_pi (A : ∀ i, Set (E i)) (hn : ∀ i, (A i).Nonempty) :
    vectorSpan ℝ (Set.pi Set.univ A) = Submodule.pi Set.univ (fun i ↦ vectorSpan ℝ (A i)) := by
  let L := vectorSpan ℝ (Set.pi Set.univ A)
  choose p hp using hn
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩ i hi
    exact vsub_mem_vectorSpan ℝ (hx i hi) (hy i hi)
  · have hs (i : ι) : vectorSpan ℝ (A i) ≤ L.comap (LinearMap.single ℝ E i) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      change Pi.single i (x - y) ∈ L
      let f := Function.update p i x
      let g := Function.update p i y
      have hf : f ∈ Set.pi Set.univ A := by
        intro j _
        by_cases he : j = i
        · subst j
          simpa [f] using hx
        · simpa [f, Function.update_of_ne he] using hp j
      have hg : g ∈ Set.pi Set.univ A := by
        intro j _
        by_cases he : j = i
        · subst j
          simpa [g] using hy
        · simpa [g, Function.update_of_ne he] using hp j
      have hfg : f -ᵥ g = Pi.single i (x - y) := by
        funext j
        by_cases he : j = i
        · subst j
          simp [f, g]
        · simp [f, g, Function.update_of_ne he, Pi.single_eq_of_ne he]
      rw [← hfg]
      exact vsub_mem_vectorSpan ℝ hf hg
    intro x hx
    rw [← LinearMap.sum_single_apply E x]
    apply Submodule.sum_mem L
    intro i _
    exact hs i (hx i (Set.mem_univ _))

/-- Affine dimensions add for nonempty Cartesian products. `vectorSpan` is the
    direction subspace of the corresponding real affine hull. -/
theorem affineFinrank_pi (A : ∀ i, Set (E i)) (hn : ∀ i, (A i).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (Set.pi Set.univ A)) =
      ∑ i, Module.finrank ℝ (vectorSpan ℝ (A i)) := by
  rw [span_pi A hn]
  let L (i : ι) := vectorSpan ℝ (A i)
  let e : ↥(Submodule.pi Set.univ L) ≃ₗ[ℝ] (∀ i, ↥(L i)) :=
    { toFun := fun x i ↦ ⟨x.val i, x.property i (Set.mem_univ _)⟩
      invFun := fun x ↦ ⟨fun i ↦ (x i).val, fun i _ ↦ (x i).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq.trans (Module.finrank_pi_fintype ℝ)

end ProductSets

section Coordinates

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

local instance componentFintype (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite _

/-- A vector is equivalent to its restrictions to the actual connected components. -/
def componentCoordinates : (V → ℝ) ≃ₗ[ℝ] (∀ c : G.ConnectedComponent, c → ℝ) where
  toFun x c v := x v.val
  invFun y v := y (G.connectedComponentMk v) ⟨v, rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext c v
    obtain ⟨v, hv⟩ := v
    change G.connectedComponentMk v = c at hv
    subst c
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev liftSet (c : G.ConnectedComponent) (B : Finset c) : Finset V :=
  B.map (Function.Embedding.subtype _)

omit [Fintype V] [DecidableEq V] in
private theorem connected_liftSet_iff (c : G.ConnectedComponent) (B : Finset c) :
    (G.induce (liftSet G c B : Set V)).Connected ↔
      (c.toSimpleGraph.induce (B : Set c)).Connected := by
  let e : c.toSimpleGraph.induce (B : Set c) ≃g G.induce (Subtype.val '' (B : Set c)) :=
    { toEquiv := Equiv.Set.imageOfInjOn Subtype.val _ Subtype.val_injective.injOn
      map_rel_iff' := Iff.rfl }
  rw [Finset.coe_map]
  exact e.connected_iff.symm

private theorem mem_building_iff {W : Type*} [Fintype W] (H : SimpleGraph W) (B : Finset W) :
    B ∈ buildingSet H ↔ (H.induce (B : Set W)).Connected := by
  classical
  unfold buildingSet
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

omit [DecidableEq V] in
private theorem liftSet_mem_building (c : G.ConnectedComponent) (B : Finset c) :
    liftSet G c B ∈ buildingSet G ↔ B ∈ buildingSet c.toSimpleGraph := by
  rw [mem_building_iff, mem_building_iff, connected_liftSet_iff]

omit [DecidableEq V] in
private theorem liftSet_surj {B : Finset V} (h : B ∈ buildingSet G) :
    ∃ c : G.ConnectedComponent, ∃ S ∈ buildingSet c.toSimpleGraph, liftSet G c S = B := by
  have hconn : (G.induce (B : Set V)).Connected := (mem_building_iff G B).mp h
  obtain ⟨v⟩ := hconn.nonempty
  let c := G.connectedComponentMk v.val
  have hmem (x : V) (hx : x ∈ B) : x ∈ c.supp :=
    ConnectedComponent.sound ((hconn.preconnected ⟨x, hx⟩ v).map
      (SimpleGraph.Embedding.induce (B : Set V)).toHom)
  let S := B.preimage (Subtype.val : c → V) Subtype.val_injective.injOn
  have he : liftSet G c S = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := (mem_map (f := Function.Embedding.subtype (· ∈ c.supp))).mp hx
      exact mem_preimage.mp ha
    · intro hx
      exact (mem_map (f := Function.Embedding.subtype (· ∈ c.supp))).mpr
        ⟨⟨x, hmem x hx⟩, mem_preimage.mpr hx, rfl⟩
  exact ⟨c, S, (liftSet_mem_building G _ _).mp (he.symm ▸ h), he⟩

omit [DecidableEq V] in
private theorem liftSet_injOn [Fintype G.ConnectedComponent] : Set.InjOn
    (fun t : Σ c : G.ConnectedComponent, Finset c ↦ liftSet G t.1 t.2)
    (↑(univ.sigma fun c : G.ConnectedComponent ↦ buildingSet c.toSimpleGraph) :
      Set (Σ c : G.ConnectedComponent, Finset c)) := by
  rintro ⟨c, A⟩ hA ⟨d, B⟩ hB he
  have hc : (c.toSimpleGraph.induce (A : Set c)).Connected :=
    (mem_building_iff c.toSimpleGraph A).mp (mem_sigma.mp hA).2
  obtain ⟨x⟩ := hc.nonempty
  have hx : x.val.val ∈ liftSet G c A := mem_map_of_mem _ x.property
  change liftSet G c A = liftSet G d B at he
  rw [he] at hx
  obtain ⟨y, _, hy⟩ := (mem_map (f := Function.Embedding.subtype (· ∈ d.supp))).mp hx
  have hy' : y.val = x.val.val := hy
  have hcd := ConnectedComponent.eq_of_common_vertex x.val.property (hy' ▸ y.property)
  subst d
  exact congrArg (Sigma.mk c) (Finset.map_injective _ he)

private theorem sum_building [Fintype G.ConnectedComponent] {M : Type*} [AddCommMonoid M]
    (f : Finset V → M) :
    (∑ B ∈ buildingSet G, f B) =
      ∑ c : G.ConnectedComponent, ∑ B ∈ buildingSet c.toSimpleGraph, f (liftSet G c B) := by
  let F := fun t : Σ c : G.ConnectedComponent, Finset c ↦ liftSet G t.1 t.2
  have he : (univ.sigma fun c : G.ConnectedComponent ↦ buildingSet c.toSimpleGraph).image F =
      buildingSet G := by
    ext B
    constructor
    · intro h
      obtain ⟨⟨c, A⟩, hA, rfl⟩ := mem_image.mp h
      exact (liftSet_mem_building G _ _).mpr (mem_sigma.mp hA).2
    · intro h
      obtain ⟨c, A, hA, he⟩ := liftSet_surj G h
      exact mem_image.mpr ⟨⟨c, A⟩, mem_sigma.mpr ⟨mem_univ _, hA⟩, he⟩
  rw [← he, sum_image (liftSet_injOn G), Finset.sum_sigma']

private abbrev insertCoordinate (c : G.ConnectedComponent) :
    (c → ℝ) →ₗ[ℝ] (∀ d : G.ConnectedComponent, d → ℝ) :=
  LinearMap.single ℝ (fun d : G.ConnectedComponent ↦ d → ℝ) c

omit [Fintype V] in
private theorem unitVertex_component (c : G.ConnectedComponent) (v : c) :
    componentCoordinates G (unitVertex v.val) = insertCoordinate G c (unitVertex v) := by
  let z : ∀ d : G.ConnectedComponent, d → ℝ := Pi.single c (unitVertex v)
  funext d x
  by_cases he : d = c
  · subst d
    change unitVertex v.val x.val = z c x
    have hz : z c = unitVertex v := Pi.single_eq_same _ _
    rw [hz]
    by_cases h : x = v
    · subst x
      simp [unitVertex]
    · have hne : x.val ≠ v.val := Subtype.val_injective.ne h
      simp [unitVertex, Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
  · have hne : x.val ≠ v.val := fun h ↦ he
      (ConnectedComponent.eq_of_common_vertex x.property (h.symm ▸ v.property))
    change unitVertex v.val x.val = z d x
    have hz : z d = 0 := by simp only [z, Pi.single_eq_of_ne he]
    rw [hz]
    simp [unitVertex, Pi.single_eq_of_ne hne]

omit [Fintype V] in
private theorem simplex_component (c : G.ConnectedComponent) (B : Finset c) :
    componentCoordinates G '' simplex (liftSet G c B) = insertCoordinate G c '' simplex B := by
  change (componentCoordinates G).toLinearMap '' simplex (liftSet G c B) = _
  rw [simplex, LinearMap.image_convexHull, simplex, LinearMap.image_convexHull]
  congr 1
  rw [Set.image_image, Set.image_image, Finset.coe_map, Set.image_image]
  exact Set.image_congr (fun v _ ↦ unitVertex_component G c v)

omit [Fintype V] [DecidableEq V] in
private theorem sum_insertCoordinate [Fintype G.ConnectedComponent]
    (A : ∀ c : G.ConnectedComponent, Set (c → ℝ)) :
    (∑ c, insertCoordinate G c '' A c) = Set.pi Set.univ A := by
  ext x
  rw [Set.mem_finsetSum]
  constructor
  · rintro ⟨f, hf, rfl⟩
    choose y hy he using fun i ↦ hf (i := i) (mem_univ i)
    have hf' : f = fun i ↦ Pi.single i (y i) := funext fun i ↦ (he i).symm
    rw [hf', LinearMap.sum_single_apply]
    exact fun i _ ↦ hy i
  · intro hx
    exact ⟨fun i ↦ Pi.single i (x i), fun hi ↦ ⟨_, hx _ (Set.mem_univ _), rfl⟩,
      LinearMap.sum_single_apply _ x⟩

/-- The original Minkowski sum becomes the Cartesian product of the original component sums. -/
theorem graphAssociahedron_components [Fintype G.ConnectedComponent] :
    componentCoordinates G '' graphAssociahedron G =
      Set.pi Set.univ (fun c : G.ConnectedComponent ↦ graphAssociahedron c.toSimpleGraph) := by
  unfold graphAssociahedron
  change (componentCoordinates G).toLinearMap '' (∑ B ∈ buildingSet G, simplex B) = _
  rw [Set.image_finsetSum (componentCoordinates G).toLinearMap, sum_building G]
  calc
    _ = ∑ c : G.ConnectedComponent, ∑ B ∈ buildingSet c.toSimpleGraph,
        insertCoordinate G c '' simplex B := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_congr rfl (fun B _ ↦ simplex_component G c B)
    _ = ∑ c : G.ConnectedComponent, insertCoordinate G c ''
        (∑ B ∈ buildingSet c.toSimpleGraph, simplex B) := by
      apply Finset.sum_congr rfl
      intro c _
      exact (Set.image_finsetSum (insertCoordinate G c) _ _).symm
    _ = _ := sum_insertCoordinate G _

private abbrev continuousComponents [Fintype G.ConnectedComponent] :
    (V → ℝ) ≃L[ℝ] (∀ c : G.ConnectedComponent, c → ℝ) :=
  (componentCoordinates G).toContinuousLinearEquiv

/-- Nonempty faces of the original graph polytope are tuples of nonempty faces of
    its actual component polytopes. The whole face is included. -/
def componentFaceEquiv [Fintype G.ConnectedComponent] :
    NonemptyFaces G ≃ (∀ c : G.ConnectedComponent, NonemptyFaces c.toSimpleGraph) :=
  (GeometricIso.facesEquiv (continuousComponents G) (graphAssociahedron_components G)).trans
    (productFaceEquiv (fun c : G.ConnectedComponent ↦ graphAssociahedron c.toSimpleGraph))

/-- The original face becomes a Cartesian product in the component coordinates. -/
theorem componentFaceEquiv_image [Fintype G.ConnectedComponent] (F : NonemptyFaces G) :
    componentCoordinates G '' F.val =
      Set.pi Set.univ (fun c : G.ConnectedComponent ↦ (componentFaceEquiv G F c).val) :=
  productFaceEquiv_val _ (GeometricIso.facesEquiv (continuousComponents G)
    (graphAssociahedron_components G) F)

/-- The actual real affine-hull dimension of each face is the sum of its component dimensions. -/
theorem faceDimension_components [Fintype G.ConnectedComponent] (F : NonemptyFaces G) :
    faceDimension G F = ∑ c : G.ConnectedComponent,
      faceDimension c.toSimpleGraph (componentFaceEquiv G F c) := by
  unfold faceDimension
  rw [← GeometricIso.finrank_image (continuousComponents G) F.val]
  change Module.finrank ℝ (vectorSpan ℝ (componentCoordinates G '' F.val)) = _
  rw [componentFaceEquiv_image]
  exact affineFinrank_pi _ (fun c ↦ (componentFaceEquiv G F c).property.2)

/-- The h-polynomial defined by real affine dimensions of the original faces is multiplicative. -/
theorem geometricH_components [Fintype G.ConnectedComponent] :
    geometricH G = ∏ c : G.ConnectedComponent, geometricH c.toSimpleGraph := by
  unfold geometricH
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (componentFaceEquiv G)
  intro F
  rw [faceDimension_components, Finset.prod_pow_eq_pow_sum]

end Coordinates

section CliqueUnion

open SimpleGraph

attribute [local instance] componentFintype

private abbrev cliqueGeometricH (m : Size) := geometricH (⊤ : SimpleGraph (Fin m.val))

/-- A disjoint union of complete graphs has the product of the original geometric clique rows. -/
theorem geometricH_unionOfCliques (s : List Size) :
    geometricH (unionOfCliques s) = (s.map cliqueGeometricH).prod := by
  let : Fintype (unionOfCliques s).ConnectedComponent := Fintype.ofFinite _
  rw [geometricH_components, ← List.ofFn_getElem_eq_map s cliqueGeometricH, List.prod_ofFn]
  symm
  apply Fintype.prod_equiv (HIdentification.cliqueComponents s)
  intro j
  exact GeometricIso.geometricH_iso (HIdentification.cliqueComponentIso s j)

/-- The product formula for any vertex labelling of the same disjoint union. -/
theorem geometricH_of_iso_union {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : List Size} (e : G ≃g unionOfCliques s) :
    geometricH G = (s.map (fun m ↦ geometricH (⊤ : SimpleGraph (Fin m.val)))).prod :=
  (GeometricIso.geometricH_iso e).trans (geometricH_unionOfCliques s)

end CliqueUnion

#print axioms exposed_pi
#print axioms productFaceEquiv
#print axioms affineFinrank_pi
#print axioms componentCoordinates
#print axioms graphAssociahedron_components
#print axioms componentFaceEquiv
#print axioms componentFaceEquiv_image
#print axioms faceDimension_components
#print axioms geometricH_components
#print axioms geometricH_unionOfCliques
#print axioms geometricH_of_iso_union

end ClusterGraphAudit.Geometry
