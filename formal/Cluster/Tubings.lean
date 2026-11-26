import Mathlib

/-!
# Tubings on the actual connected components of a graph

The reduced nested-set convention omits the full vertex set of each connected
component. The geometric face theorem assigns a tubing with `k` tubes to a
face of dimension `|V| - |components| - k`.
-/

noncomputable section
open scoped Classical BigOperators

namespace ClusterGraphAudit.Tubings

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A proper tube is a nonempty connected induced set strictly inside a component. -/
def Tube := {S : Set V // (G.induce S).Connected ∧ ∃ c : G.ConnectedComponent, S ⊂ c.supp}

/-- Compatibility is nesting, or disjointness with no edge between the two tubes. -/
def Compatible (S T : Set V) : Prop :=
  S ⊆ T ∨ T ⊆ S ∨ (Disjoint S T ∧ ∀ ⦃v w⦄, v ∈ S → w ∈ T → ¬ G.Adj v w)

/-- The empty tubing is allowed and represents the whole polytope. -/
def Tubing := {ts : Finset (Tube G) //
  (ts : Set (Tube G)).Pairwise (fun a b ↦ Compatible G a.val b.val)}

/-- The proper sets of the graphical building set are its nonmaximal connected sets. -/
theorem proper_iff_nonmaximal (S : Set V) (hS : (G.induce S).Connected) :
    (∃ c : G.ConnectedComponent, S ⊂ c.supp) ↔
      ¬ Maximal (fun U : Set V ↦ (G.induce U).Connected) S := by
  constructor
  · rintro ⟨c, hc⟩ hm
    exact (Set.ssubset_iff_subset_ne.mp hc).2
      (Set.Subset.antisymm hc.le (hm.2 c.connected_toSimpleGraph hc.le))
  · intro hn
    obtain ⟨x⟩ := hS.nonempty
    let c := G.connectedComponentMk x.val
    have hsubset : S ⊆ c.supp := by
      intro y hy
      exact ConnectedComponent.sound
        ((hS.preconnected ⟨y, hy⟩ x).map (Embedding.induce S).toHom)
    refine ⟨c, Set.ssubset_iff_subset_ne.mpr ⟨hsubset, ?_⟩⟩
    intro he
    exact hn (he.symm ▸ c.maximal_connected_induce_supp)

private theorem supp_eq_univ_of_connected (hG : G.Connected) (c : G.ConnectedComponent) :
    c.supp = Set.univ := by
  obtain ⟨v, rfl⟩ := c.exists_rep
  apply Set.eq_univ_of_forall
  intro w
  exact SimpleGraph.ConnectedComponent.sound (hG.preconnected w v)

private def inducedImageIso (c : G.ConnectedComponent) (U : Set c) :
    c.toSimpleGraph.induce U ≃g G.induce (Subtype.val '' U) where
  toEquiv := Equiv.Set.imageOfInjOn Subtype.val U Subtype.val_injective.injOn
  map_rel_iff' := Iff.rfl

/-- Include a proper tube of the induced component into the original vertex set. -/
def liftTube (c : G.ConnectedComponent) (S : Tube c.toSimpleGraph) : Tube G := by
  refine ⟨Subtype.val '' S.val, (inducedImageIso G c S.val).connected_iff.mp S.property.1, c, ?_⟩
  obtain ⟨d, hd⟩ := S.property.2
  rw [supp_eq_univ_of_connected _ c.connected_toSimpleGraph d] at hd
  have hproper := (Set.ssubset_iff_subset_ne.mp hd).2
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · intro h
    apply hproper
    apply Set.eq_univ_of_forall
    intro x
    have hx : (x : V) ∈ Subtype.val '' S.val := h ▸ x.property
    obtain ⟨y, hy, he⟩ := hx
    exact Subtype.val_injective he ▸ hy

private theorem lift_sigma_injective : Function.Injective (fun S : Σ c : G.ConnectedComponent,
    Tube c.toSimpleGraph ↦ liftTube G S.1 S.2) := by
  rintro ⟨c, s⟩ ⟨d, t⟩ h
  have he : (Subtype.val '' s.val : Set V) = Subtype.val '' t.val := congrArg Subtype.val h
  obtain ⟨x⟩ := s.property.1.nonempty
  have hx : (x.val : V) ∈ Subtype.val '' t.val := he ▸ ⟨x.val, x.property, rfl⟩
  obtain ⟨y, _, hy⟩ := hx
  have hcd : c = d := ConnectedComponent.eq_of_common_vertex x.val.property (hy ▸ y.property)
  subst d
  have hst : s = t := Subtype.ext ((Set.image_injective.mpr Subtype.val_injective) he)
  rw [hst]

private theorem lift_sigma_surjective : Function.Surjective (fun S : Σ c : G.ConnectedComponent,
    Tube c.toSimpleGraph ↦ liftTube G S.1 S.2) := by
  intro S
  obtain ⟨c, hc⟩ := S.property.2
  obtain ⟨hsub, hne⟩ := Set.ssubset_iff_subset_ne.mp hc
  let U : Set c := Subtype.val ⁻¹' S.val
  have hsubset : S.val ⊆ Set.range (Subtype.val : c → V) := fun v hv ↦ ⟨⟨v, hsub hv⟩, rfl⟩
  have him : (Subtype.val '' U : Set V) = S.val := Set.image_preimage_eq_of_subset hsubset
  have hconn : (c.toSimpleGraph.induce U).Connected :=
    (inducedImageIso G c U).connected_iff.mpr (him.symm ▸ S.property.1)
  let base := (c.connected_toSimpleGraph.nonempty).some
  let d := c.toSimpleGraph.connectedComponentMk base
  have hstrict : U ⊂ d.supp := by
    rw [supp_eq_univ_of_connected _ c.connected_toSimpleGraph d]
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, ?_⟩
    intro hu
    apply hne
    rw [← him, hu]
    ext v
    exact ⟨fun ⟨w, _, hw⟩ ↦ hw ▸ w.property, fun hv ↦ ⟨⟨v, hv⟩, trivial, rfl⟩⟩
  exact ⟨⟨c, ⟨U, hconn, d, hstrict⟩⟩, Subtype.ext him⟩

/-- Every proper tube of the graph arises in a unique actual connected component. -/
def tubeEquiv : (Σ c : G.ConnectedComponent, Tube c.toSimpleGraph) ≃ Tube G :=
  Equiv.ofBijective _ ⟨lift_sigma_injective G, lift_sigma_surjective G⟩

@[simp]
theorem tubeEquiv_apply (c : G.ConnectedComponent) (S : Tube c.toSimpleGraph) :
    tubeEquiv G ⟨c, S⟩ = liftTube G c S := rfl

@[simp]
theorem liftTube_val (c : G.ConnectedComponent) (S : Tube c.toSimpleGraph) :
    (liftTube G c S).val = Subtype.val '' S.val := rfl

private theorem compatible_lift_iff (c : G.ConnectedComponent) (S T : Tube c.toSimpleGraph) :
    Compatible G (liftTube G c S).val (liftTube G c T).val ↔
      Compatible c.toSimpleGraph S.val T.val := by
  have hadj :
      (∀ ⦃v w : V⦄, v ∈ Subtype.val '' S.val → w ∈ Subtype.val '' T.val → ¬ G.Adj v w) ↔
        (∀ ⦃v w : c⦄, v ∈ S.val → w ∈ T.val → ¬ c.toSimpleGraph.Adj v w) := by
    constructor
    · intro h v w hv hw
      exact h ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    · rintro h _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
      exact h hv hw
  simp only [Compatible, liftTube_val, Set.image_subset_image_iff Subtype.val_injective,
    Set.disjoint_image_iff Subtype.val_injective, hadj]

private theorem compatible_of_ne_component {c d : G.ConnectedComponent} (hne : c ≠ d)
    (S : Tube c.toSimpleGraph) (T : Tube d.toSimpleGraph) :
    Compatible G (liftTube G c S).val (liftTube G d T).val := by
  have hS : (liftTube G c S).val ⊆ c.supp := by
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  have hT : (liftTube G d T).val ⊆ d.supp := by
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  refine Or.inr (Or.inr ⟨(G.pairwise_disjoint_supp_connectedComponent hne).mono hS hT, ?_⟩)
  intro v w hv hw hadj
  exact hne (ConnectedComponent.eq_of_common_vertex
    (c.mem_supp_of_adj_mem_supp (hS hv) hadj) (hT hw))

private theorem liftTube_injective (c : G.ConnectedComponent) :
    Function.Injective (liftTube G c) := by
  intro S T h
  exact Subtype.ext ((Set.image_injective.mpr Subtype.val_injective) (congrArg Subtype.val h))

private def splitTubing (T : Tubing G) (c : G.ConnectedComponent) : Tubing c.toSimpleGraph := by
  refine ⟨T.val.preimage (liftTube G c) (liftTube_injective G c).injOn, ?_⟩
  intro S hS U hU hne
  exact (compatible_lift_iff G c S U).mp (T.property
    (Finset.mem_preimage.mp hS) (Finset.mem_preimage.mp hU)
    ((liftTube_injective G c).ne hne))

private theorem mem_split (T : Tubing G) (c : G.ConnectedComponent) (S : Tube c.toSimpleGraph) :
    S ∈ (splitTubing G T c).val ↔ liftTube G c S ∈ T.val :=
  Finset.mem_preimage (hf := (liftTube_injective G c).injOn)

section Components

variable [Fintype G.ConnectedComponent]

private def mergeTubings (ts : ∀ c : G.ConnectedComponent, Tubing c.toSimpleGraph) :
    Tubing G := by
  refine ⟨(Finset.univ.sigma (fun c ↦ (ts c).val)).map (tubeEquiv G).toEmbedding, ?_⟩
  intro S hS T hT hne
  obtain ⟨⟨c, s⟩, hs, rfl⟩ := Finset.mem_map.mp hS
  obtain ⟨⟨d, t⟩, ht, rfl⟩ := Finset.mem_map.mp hT
  by_cases h : c = d
  · subst d
    apply (compatible_lift_iff G c s t).mpr
    exact (ts c).property (Finset.mem_sigma.mp hs).2 (Finset.mem_sigma.mp ht).2
      (fun e ↦ hne (by
        change s = t at e
        subst t
        rfl))
  · exact compatible_of_ne_component G h s t

private theorem mem_merge (ts : ∀ c : G.ConnectedComponent, Tubing c.toSimpleGraph)
    (S : Σ c : G.ConnectedComponent, Tube c.toSimpleGraph) :
    tubeEquiv G S ∈ (mergeTubings G ts).val ↔ S.2 ∈ (ts S.1).val := by
  change tubeEquiv G S ∈
    (Finset.univ.sigma (fun c ↦ (ts c).val)).map (tubeEquiv G).toEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨T, ht, he⟩
    have h : T = S := (tubeEquiv G).injective he
    subst T
    exact (Finset.mem_sigma.mp ht).2
  · intro hs
    exact ⟨S, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩

/-- Restriction and disjoint union are inverse operations on actual compatible tube sets. -/
def componentEquiv : Tubing G ≃ (∀ c : G.ConnectedComponent, Tubing c.toSimpleGraph) where
  toFun := splitTubing G
  invFun := mergeTubings G
  left_inv T := by
    apply Subtype.ext
    ext S
    obtain ⟨U, rfl⟩ := (tubeEquiv G).surjective S
    exact (mem_merge G _ U).trans (mem_split G T U.1 U.2)
  right_inv ts := by
    funext c
    apply Subtype.ext
    ext S
    exact (mem_split G _ c S).trans (mem_merge G ts ⟨c, S⟩)

/-- Tube counts add under the component equivalence. -/
theorem card_componentEquiv (T : Tubing G) :
    T.val.card = ∑ c, ((componentEquiv G T) c).val.card := by
  have h := congrArg (fun T : Tubing G ↦ T.val.card) ((componentEquiv G).left_inv T)
  change ((Finset.univ.sigma (fun c ↦ ((componentEquiv G T) c).val)).map
    (tubeEquiv G).toEmbedding).card = _ at h
  rw [Finset.card_map, Finset.card_sigma] at h
  exact h.symm

end Components

private theorem walk_crosses {W : Type*} {H : SimpleGraph W} (S : Set W) {a b : W}
    (p : H.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, H.Adj u v := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons a u b hadj p ih =>
    by_cases hu : u ∈ S
    · exact ih hu hb
    · exact ⟨a, ha, u, hu, hadj⟩

/-- For disjoint connected sets, touching is equivalent to connectedness of their union. -/
theorem connected_union_iff_edge (S T : Set V) (hS : (G.induce S).Connected)
    (hT : (G.induce T).Connected) (hd : Disjoint S T) :
    (G.induce (S ∪ T)).Connected ↔ ∃ a ∈ S, ∃ b ∈ T, G.Adj a b := by
  constructor
  · intro h
    obtain ⟨a⟩ := hS.nonempty
    obtain ⟨b⟩ := hT.nonempty
    have hba : b.val ∉ S := fun hb ↦ Set.disjoint_left.mp hd hb b.property
    let aU : ↥(S ∪ T) := ⟨a.val, Or.inl a.property⟩
    let bU : ↥(S ∪ T) := ⟨b.val, Or.inr b.property⟩
    obtain ⟨p⟩ := h.preconnected aU bU
    obtain ⟨u, hu, v, hv, hadj⟩ := walk_crosses (Subtype.val ⁻¹' S) p a.property hba
    exact ⟨u.val, hu, v.val, v.property.resolve_left hv, hadj⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    let aU : ↥(S ∪ T) := ⟨a, Or.inl ha⟩
    let bU : ↥(S ∪ T) := ⟨b, Or.inr hb⟩
    have he : (G.induce (S ∪ T)).Adj aU bU := hab
    refine (SimpleGraph.connected_iff_exists_forall_reachable (G := G.induce (S ∪ T))).mpr
      ⟨aU, ?_⟩
    intro v
    rcases v.property with hv | hv
    · exact (hS.preconnected ⟨a, ha⟩ ⟨v.val, hv⟩).map
        (G.induceHomOfLE Set.subset_union_left).toHom
    · exact he.reachable.trans ((hT.preconnected ⟨b, hb⟩ ⟨v.val, hv⟩).map
        (G.induceHomOfLE Set.subset_union_right).toHom)

/-- A connected set has a vertex in none of the tubing members strictly contained in it. -/
theorem exists_private_vertex (T : Tubing G) (S : Set V) (hS : (G.induce S).Connected) :
    ∃ x ∈ S, ∀ U ∈ T.val, U.val ⊂ S → x ∉ U.val := by
  by_contra hn
  have hcover (x : V) (hx : x ∈ S) : ∃ U ∈ T.val, U.val ⊂ S ∧ x ∈ U.val := by
    by_contra he
    exact hn ⟨x, hx, fun U hu hsub hmem ↦ he ⟨U, hu, hsub, hmem⟩⟩
  obtain ⟨a⟩ := hS.nonempty
  obtain ⟨B, hbT, hbS, _⟩ := hcover a.val a.property
  let candidates := T.val.filter (fun U ↦ U.val ⊂ S)
  have hc : candidates.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨hbT, hbS⟩⟩
  obtain ⟨U, hU⟩ := candidates.exists_maximalFor (fun U : Tube G ↦ U.val) hc
  obtain ⟨huT, huS⟩ := Finset.mem_filter.mp hU.1
  obtain ⟨u⟩ := U.property.1.nonempty
  obtain ⟨v, hvS, hvU⟩ := Set.exists_of_ssubset huS
  let uS : S := ⟨u.val, huS.le u.property⟩
  let vS : S := ⟨v, hvS⟩
  obtain ⟨w⟩ := hS.preconnected uS vS
  obtain ⟨y, hy, z, hz, hadj⟩ := walk_crosses (Subtype.val ⁻¹' U.val) w u.property hvU
  obtain ⟨Z, hzT, hzS, hzz⟩ := hcover z.val z.property
  have hne : U ≠ Z := fun e ↦ hz (e.symm ▸ hzz)
  rcases T.property huT hzT hne with hUZ | hZU | ⟨_, hd⟩
  · exact hz (hU.2 (Finset.mem_filter.mpr ⟨hzT, hzS⟩) hUZ hzz)
  · exact hz (hZU hzz)
  · exact hd hy hzz hadj

/-- A tubing of a connected finite graph has at most `|V| - 1` members. -/
theorem card_lt_of_connected [Fintype V] (hG : G.Connected) (T : Tubing G) :
    T.val.card < Fintype.card V := by
  choose f hf using fun U : T.val ↦ exists_private_vertex G T U.val.val U.val.property.1
  have hinj : Function.Injective f := by
    intro U Z he
    apply Subtype.ext
    by_contra hne
    rcases T.property U.property Z.property hne with hUZ | hZU | ⟨hd, _⟩
    · have hstrict : U.val.val ⊂ Z.val.val :=
        Set.ssubset_iff_subset_ne.mpr ⟨hUZ, fun h ↦ hne (Subtype.ext h)⟩
      exact (hf Z).2 U.val U.property hstrict (he ▸ (hf U).1)
    · have hstrict : Z.val.val ⊂ U.val.val :=
        Set.ssubset_iff_subset_ne.mpr ⟨hZU, fun h ↦ hne (Subtype.ext h.symm)⟩
      exact (hf U).2 Z.val Z.property hstrict (he.symm ▸ (hf Z).1)
    · exact Set.disjoint_left.mp hd (hf U).1 (he.symm ▸ (hf Z).1)
  obtain ⟨root, _, hroot⟩ := exists_private_vertex G T Set.univ (G.induceUnivIso.connected_iff.mpr hG)
  have hout : root ∉ Set.range f := by
    rintro ⟨U, rfl⟩
    obtain ⟨c, hc⟩ := U.val.property.2
    rw [supp_eq_univ_of_connected G hG c] at hc
    exact hroot U.val U.property hc (hf U).1
  simpa only [Fintype.card_coe] using Fintype.card_lt_of_injective_of_notMem f hinj hout

section Finite

variable [Finite V]

instance : Finite (Tube G) := by unfold Tube; infer_instance
instance : Finite (Tubing G) := by unfold Tubing; infer_instance

noncomputable instance : Fintype (Tubing G) := Fintype.ofFinite _

/-- The dimension of the graphical nested-set model. -/
def dimension : ℕ := Nat.card V - Nat.card G.ConnectedComponent

omit [Finite V] in
theorem dimension_connected (hG : G.Connected) : dimension G = Nat.card V - 1 := by
  let : Nonempty G.ConnectedComponent := hG.nonempty.map G.connectedComponentMk
  let : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  rw [dimension, Nat.card_unique (α := G.ConnectedComponent)]

theorem card_le_dimension_connected (hG : G.Connected) (T : Tubing G) :
    T.val.card ≤ dimension G := by
  let := Fintype.ofFinite V
  rw [dimension_connected G hG, Nat.card_eq_fintype_card]
  have hlt := card_lt_of_connected G hG T
  omega

variable [Fintype G.ConnectedComponent]

/-- The dimension `|V| - |components|` is the sum of the component dimensions. -/
theorem dimension_eq_sum : dimension G = ∑ c : G.ConnectedComponent, dimension c.toSimpleGraph := by
  have hV : Nat.card V = ∑ c : G.ConnectedComponent, Nat.card c := by
    let := Fintype.ofFinite V
    let (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite _
    let e : V ≃ (Σ c : G.ConnectedComponent, ↥c) :=
      (Equiv.sigmaFiberEquiv G.connectedComponentMk).symm
    simpa only [Nat.card_eq_fintype_card, Fintype.card_sigma] using Fintype.card_congr e
  have hc (c : G.ConnectedComponent) : 1 ≤ Nat.card c :=
    Nat.card_pos_iff.mpr ⟨c.connected_toSimpleGraph.nonempty, inferInstance⟩
  simp only [fun c : G.ConnectedComponent ↦ dimension_connected _ c.connected_toSimpleGraph]
  rw [dimension, hV, Finset.sum_tsub_distrib _ (fun c _ ↦ hc c)]
  simp [Nat.card_eq_fintype_card]

/-- The face dimension of a tubing adds under restriction to the components. -/
theorem exponent_eq_sum (T : Tubing G) : dimension G - T.val.card =
    ∑ c : G.ConnectedComponent, (dimension c.toSimpleGraph - ((componentEquiv G T) c).val.card) := by
  rw [dimension_eq_sum G, card_componentEquiv G T]
  exact (Finset.sum_tsub_distrib Finset.univ
    (f := fun c : G.ConnectedComponent ↦ dimension c.toSimpleGraph)
    (g := fun c ↦ ((componentEquiv G T) c).val.card)
    (fun c _ ↦ card_le_dimension_connected _ c.connected_toSimpleGraph _)).symm

theorem card_le_dimension (T : Tubing G) : T.val.card ≤ dimension G := by
  rw [dimension_eq_sum G, card_componentEquiv G T]
  exact Finset.sum_le_sum (fun c _ ↦ card_le_dimension_connected _ c.connected_toSimpleGraph _)

/-- Sum over original tubings when a weight factors over their component restrictions. -/
theorem sum_component_weights {R : Type*} [CommSemiring R]
    (weight : Tubing G → R) (localWeight : ∀ c : G.ConnectedComponent, Tubing c.toSimpleGraph → R)
    (hweight : ∀ T, weight T = ∏ c, localWeight c ((componentEquiv G T) c)) :
    (∑ T : Tubing G, weight T) = ∏ c, ∑ T : Tubing c.toSimpleGraph, localWeight c T := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (componentEquiv G) _ _ hweight

omit [Fintype G.ConnectedComponent] in
/-- Face enumerator of the reduced tubing model, evaluated at `z`. -/
def faceSum {R : Type*} [CommSemiring R] (z : R) : R :=
  ∑ T : Tubing G, z ^ (dimension G - T.val.card)

omit [Fintype G.ConnectedComponent] in
/-- Number of tubings of a given face dimension. -/
def faceNumber (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun T : Tubing G ↦ dimension G - T.val.card = i)).card

omit [Fintype G.ConnectedComponent] in
theorem faceSum_eq_faceNumbers {R : Type*} [CommSemiring R] (z : R) :
    faceSum G z = ∑ i ∈ Finset.range (dimension G + 1), faceNumber G i • z ^ i := by
  have h : ∀ T : Tubing G, T ∈ Finset.univ →
      dimension G - T.val.card ∈ Finset.range (dimension G + 1) := by
    intro T _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  rw [faceSum, ← Finset.sum_fiberwise_of_maps_to' h (fun i ↦ z ^ i)]
  simp [faceNumber]

/-- The face enumerator of the tubing model is multiplicative on connected components. -/
theorem faceSum_mul {R : Type*} [CommSemiring R] (z : R) :
    faceSum G z = ∏ c : G.ConnectedComponent, faceSum c.toSimpleGraph z := by
  apply sum_component_weights G
  intro T
  rw [exponent_eq_sum G T, Finset.prod_pow_eq_pow_sum]

omit [Fintype G.ConnectedComponent] in
/-- Equation (3.14) in the tubing model, with the exponent equal to face dimension. -/
def hPolynomial : Polynomial ℤ := faceSum G (Polynomial.X - 1 : Polynomial ℤ)

/-- The combinatorial `h`-polynomial of the whole graph is the component product. -/
theorem hPolynomial_mul :
    hPolynomial G = ∏ c : G.ConnectedComponent, hPolynomial c.toSimpleGraph :=
  faceSum_mul G _

omit [Fintype G.ConnectedComponent] in
/-- Transfer from an independently identified face type and dimension to the tubing sum. -/
theorem hPolynomial_of_face_equiv {Faces : Type*} [Fintype Faces] (e : Faces ≃ Tubing G)
    (faceDim : Faces → ℕ) (hd : ∀ f, faceDim f = dimension G - (e f).val.card) :
    (∑ f : Faces, (Polynomial.X - 1 : Polynomial ℤ) ^ faceDim f) = hPolynomial G := by
  exact Fintype.sum_equiv e _ _ (fun f ↦ by rw [hd f])

end Finite

#print axioms tubeEquiv
#print axioms proper_iff_nonmaximal
#print axioms componentEquiv
#print axioms card_componentEquiv
#print axioms connected_union_iff_edge
#print axioms exists_private_vertex
#print axioms card_lt_of_connected
#print axioms dimension_eq_sum
#print axioms exponent_eq_sum
#print axioms card_le_dimension
#print axioms sum_component_weights
#print axioms faceSum_eq_faceNumbers
#print axioms faceSum_mul
#print axioms hPolynomial_mul
#print axioms hPolynomial_of_face_equiv

end ClusterGraphAudit.Tubings
