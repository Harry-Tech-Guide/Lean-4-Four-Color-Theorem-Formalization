module

public import Spec
public import FourColorTheorem.Math.SpecBridge
public import FourColorTheorem.Math.Topology.Genus
public import FourColorTheorem.Math.Topology.K5Obstruction
public import FourColorTheorem.RealPlane.FiniteDiscretize

@[expose] public section

/-!
# Grid Hypermaps, Algebraic Bridge Elimination, and Greedy Matte Contraction (`GridToHypermap.lean`)

Connects the pixel discretization `FinitePixelMap m` to the verified combinatorics engine
`Math.four_color_theorem`:
1. **Part A (`planar_four_color_of_nonbridge`):** Strong induction on `darts.length` using
   `Hypermap.deleteEdgeSubtype_isPlanar` and Euler's bridge-splitting theorem (`C' = C + 1`
   when a planar bridge is removed) to 4-color ANY planar hypermap properly across every
   non-bridge edge while keeping every face monochromatic.
2. **Part B (`gridHypermap W H`):** Explicit `W × H` pixel grid hypermap with `2WH + W + H`
   edges, `(W+1)(H+1)` corners, `WH + 1` faces, and `1` component (`V - E + F = 2 = 2C`).
3. **Part C (`four_color_real_plane_finite`):** Greedy contraction of internal same-region
   non-bridge edges via `deleteEdgeSubtype` maintaining `SameMergedFace`, yielding `ColorableWith 4 m`
   for every `Spec.SimpleMap m` with finitely many regions.
-/

namespace RealPlane

open Math
open Hypermap

/-! ## 1. Excised Subtype Lists and `deleteEdgeSubtype` Permutation Analysis -/

def filterExcise {α : Type} [DecidableEq α] : List α → (R : List α) → List { x : α // ¬ x ∈ R }
  | [], _ => []
  | x :: xs, R =>
    if hx : x ∈ R then filterExcise xs R
    else ⟨x, hx⟩ :: filterExcise xs R

theorem mem_filterExcise {α : Type} [DecidableEq α] :
    ∀ (L R : List α) (y : { x : α // ¬ x ∈ R }), y.val ∈ L → y ∈ filterExcise L R
  | [], _, y, hy => by cases hy
  | x :: xs, R, y, hy => by
    dsimp only [filterExcise]
    by_cases hx : x ∈ R
    · rw [dif_pos' hx]
      cases hy with
      | head _ => exact absurd hx y.property
      | tail _ hxs => exact mem_filterExcise xs R y hxs
    · rw [dif_neg' hx]
      cases hy with
      | head _ =>
        have heq : (⟨_, hx⟩ : { z : α // ¬ z ∈ R }) = y := Subtype.ext rfl
        rw [heq]; exact List.Mem.head _
      | tail _ hxs => exact List.Mem.tail _ (mem_filterExcise xs R y hxs)

theorem mem_of_mem_filterExcise {α : Type} [DecidableEq α] :
    ∀ (L R : List α) (z : { x : α // ¬ x ∈ R }), z ∈ filterExcise L R → z.val ∈ L
  | [], _, z, hz => by cases hz
  | x :: xs, R, z, hz => by
    dsimp only [filterExcise] at hz
    by_cases hx : x ∈ R
    · rw [dif_pos' hx] at hz
      exact List.Mem.tail x (mem_of_mem_filterExcise xs R z hz)
    · rw [dif_neg' hx] at hz
      cases hz with
      | head _ => exact List.Mem.head _
      | tail _ hzt => exact List.Mem.tail x (mem_of_mem_filterExcise xs R z hzt)

theorem filterExcise_nodup {α : Type} [DecidableEq α] :
    ∀ (L R : List α), L.Nodup → (filterExcise L R).Nodup
  | [], _, _ => List.Pairwise.nil
  | x :: xs, R, hnd => by
    cases hnd with
    | cons hx_not hxs =>
      dsimp only [filterExcise]
      by_cases hx : x ∈ R
      · rw [dif_pos' hx]; exact filterExcise_nodup xs R hxs
      · rw [dif_neg' hx]
        refine List.Pairwise.cons ?_ (filterExcise_nodup xs R hxs)
        intro y hy heq
        have hmem : y.val ∈ xs := mem_of_mem_filterExcise xs R y hy
        rw [← congrArg Subtype.val heq] at hmem
        exact hx_not x hmem rfl

theorem filterExcise_length_le {α : Type} [DecidableEq α] :
    ∀ (L R : List α), (filterExcise L R).length ≤ L.length
  | [], _ => Nat.le_refl 0
  | x :: xs, R => by
    dsimp only [filterExcise]
    by_cases hx : x ∈ R
    · rw [dif_pos' hx]; exact Nat.le_trans (filterExcise_length_le xs R) (Nat.le_succ _)
    · rw [dif_neg' hx]; exact Nat.succ_le_succ (filterExcise_length_le xs R)

theorem filterExcise_length_lt {α : Type} [DecidableEq α] :
    ∀ (L R : List α) {a : α}, a ∈ L → a ∈ R → (filterExcise L R).length < L.length
  | [], _, _, ha, _ => by cases ha
  | x :: xs, R, a, ha, haR => by
    dsimp only [filterExcise]
    by_cases hx : x ∈ R
    · rw [dif_pos' hx]
      exact Nat.lt_of_le_of_lt (filterExcise_length_le xs R) (Nat.lt_succ_self _)
    · rw [dif_neg' hx]
      cases ha with
      | head _ => exact absurd haR hx
      | tail _ hxs => exact Nat.succ_lt_succ (filterExcise_length_lt xs R hxs haR)

theorem ne_of_not_mem_pair_left {α : Type} {z a b : α} (hz : ¬ z ∈ [a, b]) : z ≠ a :=
  fun h => hz (by rw [h]; exact List.Mem.head _)

theorem ne_of_not_mem_pair_right {α : Type} {z a b : α} (hz : ¬ z ∈ [a, b]) : z ≠ b :=
  fun h => hz (by rw [h]; exact List.Mem.tail _ (List.Mem.head _))

theorem eq_or_eq_of_mem_pair {α : Type} {w a b : α} (h : w ∈ [a, b]) : w = a ∨ w = b := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ ht =>
    cases ht with
    | head => exact Or.inr rfl
    | tail _ h0 => cases h0

section DeleteEdgeFacts

theorem node_face_eq_edge (H : _root_.Hypermap) (d : H.Dart) :
    H.node.f (H.face.f d) = H.edge.f d := by
  have h := H.edge_node_face_id d
  have hi := congrArg H.edge.f h
  rw [H.edge_involution] at hi
  exact hi

theorem perm_f_inj' {D : Type} (p : Perm D) {x y : D} (h : p.f x = p.f y) : x = y := by
  calc x = p.inv (p.f x) := (p.left_inv x).symm
    _ = p.inv (p.f y) := congrArg p.inv h
    _ = y := p.left_inv y

theorem perm_iter_succ_right {D : Type} (p : Perm D) :
    ∀ (m : Nat) (x : D), Perm.iter p (m + 1) x = Perm.iter p m (p.f x)
  | 0, _ => rfl
  | m + 1, x => by
    rw [perm_iter_succ_left, perm_iter_succ_right p m x, ← perm_iter_succ_left]

theorem sameFace_iff_sameOrbit {H : _root_.Hypermap} [DecidableEq H.Dart] (darts : List H.Dart)
    (hall : ∀ d, d ∈ darts) {d1 d2 : H.Dart} :
    H.sameFace d1 d2 darts.length = true ↔ SameOrbit H.face d1 d2 := by
  rw [Hypermap.sameFace, List.contains_iff_mem,
      ← sameOrbit_iff_mem_getOrbit_of_complete H.face darts hall (Nat.le_refl _) d1 d2]

theorem bypass_of_ne {D : Type} [DecidableEq D] (p : Perm D) {a x : D} (hx : x ≠ a) :
    (bypass p a).f x = if p.f x = a then p.f a else p.f x := by
  rw [bypass_eq_swapCompLeft]
  dsimp [swapCompLeft]
  by_cases hfx : p.f x = a
  · rw [if_pos' hfx, hfx, swapFun_left]
  · rw [if_neg' hfx]
    exact swapFun_of_ne hfx (fun he => hx (perm_f_inj' p he))

theorem deleteEdgeSubtype_edge_val (H : _root_.Hypermap) [DecidableEq H.Dart] (d0 : H.Dart)
    (x : (H.deleteEdgeSubtype d0).Dart) :
    ((H.deleteEdgeSubtype d0).edge.f x).val = H.edge.f x.val := by
  change swapFun d0 (H.edge.f d0) (H.edge.f x.val) = H.edge.f x.val
  have hx1 : x.val ≠ d0 := ne_of_not_mem_pair_left x.property
  have hx2 : x.val ≠ H.edge.f d0 := ne_of_not_mem_pair_right x.property
  have he1 : H.edge.f x.val ≠ d0 := fun h => hx2 (by
    calc x.val = H.edge.f (H.edge.f x.val) := (H.edge_involution x.val).symm
      _ = H.edge.f d0 := congrArg H.edge.f h)
  have he2 : H.edge.f x.val ≠ H.edge.f d0 := fun h => hx1 (by
    calc x.val = H.edge.f (H.edge.f x.val) := (H.edge_involution x.val).symm
      _ = H.edge.f (H.edge.f d0) := congrArg H.edge.f h
      _ = d0 := H.edge_involution d0)
  exact swapFun_of_ne he1 he2

theorem reachEN_bypass_step {D : Type} [DecidableEq D] (e p : Perm D) (a x : D) :
    ReachEN e p x ((bypass p a).f x) := by
  by_cases hxa : x = a
  · subst hxa
    rw [bypass_eq_swapCompLeft]
    dsimp [swapCompLeft]
    rw [swapFun_right]
    exact reachEN_refl e p x
  · rw [bypass_of_ne p hxa]
    by_cases hfx : p.f x = a
    · rw [if_pos' hfx, ← hfx]
      exact ⟨WalkEN.step (StepEN.n_fwd x) (WalkEN.step (StepEN.n_fwd (p.f x)) (WalkEN.refl _))⟩
    · rw [if_neg' hfx]
      exact ⟨WalkEN.step (StepEN.n_fwd x) (WalkEN.refl _)⟩

theorem reachEN_bypass_step_bwd {D : Type} [DecidableEq D] (e p : Perm D) (a x : D) :
    ReachEN e p x ((bypass p a).inv x) := by
  have h := reachEN_bypass_step e p a ((bypass p a).inv x)
  rw [(bypass p a).right_inv x] at h
  exact reachEN_symm e p h

theorem reachEN_deleteEdge_imp_uncouple (H : _root_.Hypermap) [DecidableEq H.Dart] (d0 : H.Dart)
    {x y : (H.deleteEdgeSubtype d0).Dart}
    (h : ReachEN (H.deleteEdgeSubtype d0).edge (H.deleteEdgeSubtype d0).node x y) :
    ReachEN (uncoupleEdge H.hypermapToTriple d0 (H.edge.f d0)).e H.node x.val y.val := by
  let b0 := H.edge.f d0
  let e1 := (uncoupleEdge H.hypermapToTriple d0 b0).e
  have lift : ∀ {a b : H.Dart}, ReachEN e1 (bypass H.node d0) a b → ReachEN e1 H.node a b := by
    intro a b ⟨w⟩
    induction w with
    | refl z => exact reachEN_refl _ _ _
    | step st _ ih =>
      refine reachEN_trans _ _ ?_ ih
      cases st with
      | e_fwd => exact ⟨WalkEN.step (StepEN.e_fwd _) (WalkEN.refl _)⟩
      | e_bwd => exact ⟨WalkEN.step (StepEN.e_bwd _) (WalkEN.refl _)⟩
      | n_fwd => exact reachEN_bypass_step e1 H.node d0 _
      | n_bwd => exact reachEN_bypass_step_bwd e1 H.node d0 _
  have hStep : ∀ {u v : (H.deleteEdgeSubtype d0).Dart},
      StepEN (H.deleteEdgeSubtype d0).edge (H.deleteEdgeSubtype d0).node u v →
      ReachEN e1 H.node u.val v.val := by
    intro u v s
    cases s with
    | e_fwd =>
      have hu : ((H.deleteEdgeSubtype d0).edge.f u).val = e1.f u.val := rfl
      rw [hu]; exact ⟨WalkEN.step (StepEN.e_fwd u.val) (WalkEN.refl _)⟩
    | e_bwd =>
      let H' := H.deleteEdgeSubtype d0
      have hv : u.val = e1.f (H'.edge.inv u).val :=
        (congrArg Subtype.val (H'.edge.right_inv u)).symm
      rw [hv]
      exact reachEN_symm _ _ ⟨WalkEN.step (StepEN.e_fwd (H'.edge.inv u).val) (WalkEN.refl _)⟩
    | n_fwd =>
      have hn : ((H.deleteEdgeSubtype d0).node.f u).val =
          (bypass (bypass H.node d0) b0).f u.val := rfl
      rw [hn]
      exact lift (reachEN_bypass_step e1 (bypass H.node d0) b0 u.val)
    | n_bwd =>
      let H' := H.deleteEdgeSubtype d0
      have h2 := reachEN_bypass_step e1 (bypass H.node d0) b0 (H'.node.inv u).val
      have hnode_inv : (H'.node.inv u).val = (bypass (bypass H.node d0) b0).inv u.val := by
        have h1 : (bypass (bypass H.node d0) b0).f (H'.node.inv u).val = u.val :=
          congrArg Subtype.val (H'.node.right_inv u)
        calc (H'.node.inv u).val = (bypass (bypass H.node d0) b0).inv ((bypass (bypass H.node d0) b0).f (H'.node.inv u).val) :=
              ((bypass (bypass H.node d0) b0).left_inv _).symm
          _ = (bypass (bypass H.node d0) b0).inv u.val := congrArg _ h1
      have hrw : (bypass (bypass H.node d0) b0).f (H'.node.inv u).val = u.val := by
        rw [hnode_inv, (bypass (bypass H.node d0) b0).right_inv]
      rw [hrw] at h2
      exact reachEN_symm _ _ (lift h2)
  rcases h with ⟨w⟩
  induction w with
  | refl z => exact reachEN_refl _ _ _
  | step s _ ih => exact reachEN_trans _ _ (hStep s) ih

theorem not_reachEN_uncouple_of_planar_bridge (H : _root_.Hypermap) [DecidableEq H.Dart]
    (darts : List H.Dart) (h_nodup : darts.Nodup) (h_all : ∀ x, x ∈ darts)
    (h_planar : H.isPlanar darts.length darts = true)
    (d0 : H.Dart) (h_bridge : SameOrbit H.face d0 (H.edge.f d0)) :
    ¬ ReachEN (uncoupleEdge H.hypermapToTriple d0 (H.edge.f d0)).e H.node d0 (H.edge.f d0) := by
  intro h_ab
  let T := H.hypermapToTriple
  let b0 := H.edge.f d0
  let T1 := uncoupleEdge T d0 b0
  have h_le : darts.length ≤ darts.length := Nat.le_refl _
  have hEuler := eulerChar_le_two_mul_numComponents H darts h_nodup h_all h_le
  have hPlanarSpec := hEuler.2.mp h_planar
  have hgd0 : genusDeficit T darts.length darts = 0 := hPlanarSpec.1
  have hab : d0 ≠ b0 := (hPlanarSpec.2 d0).symm
  have hb_e_orb : b0 ∈ getOrbit T.e darts.length d0 :=
    (sameOrbit_iff_mem_getOrbit_of_complete T.e darts h_all h_le d0 b0).mp (sameOrbit_step T.e rfl)
  have hb_f_orb : b0 ∈ getOrbit T.f darts.length d0 :=
    (sameOrbit_iff_mem_getOrbit_of_complete T.f darts h_all h_le d0 b0).mp h_bridge
  have hE1 : countOrbits T1.e darts.length darts = countOrbits T.e darts.length darts + 1 :=
    countOrbits_swapCompLeft_same T.e darts h_all h_le hab hb_e_orb
  have hF1 : countOrbits T1.f darts.length darts = countOrbits T.f darts.length darts + 1 :=
    countOrbits_swapCompRight_same T.f darts h_all h_le hab hb_f_orb
  have hN1 : countOrbits T1.n darts.length darts = countOrbits T.n darts.length darts := rfl
  let S : H.Dart → Bool := fun x => decide (ReachEN T1.e T.n d0 x ∨ ReachEN T1.e T.n b0 x)
  have hS_iff : ∀ x, S x = true ↔ ReachEN T1.e T.n d0 x ∨ ReachEN T1.e T.n b0 x := fun x =>
    decide_eq_true_iff
  have hS_T1 : ∀ {x y : H.Dart}, ReachEN T1.e T.n x y → S x = S y := fun hxy =>
    Bool.eq_iff_iff.mpr (by
      rw [hS_iff, hS_iff]
      exact ⟨fun hx => hx.elim (fun h => Or.inl (reachEN_trans _ _ h hxy)) (fun h => Or.inr (reachEN_trans _ _ h hxy)),
             fun hy => hy.elim (fun h => Or.inl (reachEN_trans _ _ h (reachEN_symm _ _ hxy)))
                              (fun h => Or.inr (reachEN_trans _ _ h (reachEN_symm _ _ hxy)))⟩)
  have hS_T : ∀ {x y : H.Dart}, ReachEN T.e T.n x y → S x = S y := by
    intro x y hxy
    have hsplit := reachEN_uncouple_split T.e T.n (rfl : b0 = T.e.f d0) hxy
    have hsplit_rev := reachEN_uncouple_split T.e T.n (rfl : b0 = T.e.f d0) (reachEN_symm T.e T.n hxy)
    exact Bool.eq_iff_iff.mpr (by
      rw [hS_iff, hS_iff]
      constructor
      · intro hx
        rcases hsplit with hd | ⟨⟨_, hby⟩ | ⟨_, hay⟩⟩
        · exact (hS_iff y).mp (hS_T1 hd ▸ (hS_iff x).mpr hx)
        · exact Or.inr hby
        · exact Or.inl hay
      · intro hy
        rcases hsplit_rev with hd | ⟨⟨_, hbx⟩ | ⟨_, hax⟩⟩
        · exact (hS_iff x).mp (hS_T1 hd ▸ (hS_iff y).mpr hy)
        · exact Or.inr hbx
        · exact Or.inl hax)
  have hpart1 := countRelClasses_partition_of_closed (ReachEN T1.e T.n) (reachEN_refl _ _)
    (fun h => reachEN_symm _ _ h) (fun h1 h2 => reachEN_trans _ _ h1 h2) S hS_T1 darts
  have hpart0 := countRelClasses_partition_of_closed (ReachEN T.e T.n) (reachEN_refl _ _)
    (fun h => reachEN_symm _ _ h) (fun h1 h2 => reachEN_trans _ _ h1 h2) S hS_T darts
  have h_out_eq : countRelClasses (ReachEN T1.e T.n) (darts.filter (fun x => !S x)) =
      countRelClasses (ReachEN T.e T.n) (darts.filter (fun x => !S x)) := by
    apply countRelClasses_eq_of_rel_iff_on_mem (ReachEN T1.e T.n) (ReachEN T.e T.n) _ _ (Nat.le_refl _)
    intro x hx y _
    have hSx : S x = false := by have := (List.mem_filter.mp hx).2; cases h : S x <;> simp_all
    have hx_na : ¬ ReachEN T1.e T.n d0 x := fun hm => by rw [(hS_iff x).mpr (Or.inl hm)] at hSx; cases hSx
    have hx_nb : ¬ ReachEN T1.e T.n b0 x := fun hm => by rw [(hS_iff x).mpr (Or.inr hm)] at hSx; cases hSx
    constructor
    · exact reachEN_uncouple_mono T.e T.n (rfl : b0 = T.e.f d0)
    · intro hxy
      rcases reachEN_uncouple_split T.e T.n (rfl : b0 = T.e.f d0) hxy with hd | ⟨⟨hxa, _⟩ | ⟨hxb, _⟩⟩
      · exact hd
      · exact absurd (reachEN_symm _ _ hxa) hx_na
      · exact absurd (reachEN_symm _ _ hxb) hx_nb
  have h_in_T : countRelClasses (ReachEN T.e T.n) (darts.filter S) = 1 := by
    apply countRelClasses_eq_one_of_forall (ReachEN T.e T.n) d0
    · intro x hx
      rcases (hS_iff x).mp (List.mem_filter.mp hx).2 with hdx | hbx
      · exact reachEN_uncouple_mono T.e T.n (rfl : b0 = T.e.f d0) hdx
      · exact reachEN_trans T.e T.n ⟨WalkEN.step (StepEN.e_fwd d0) (WalkEN.refl _)⟩
          (reachEN_uncouple_mono T.e T.n (rfl : b0 = T.e.f d0) hbx)
    · intro hnil
      have ha_in : d0 ∈ darts.filter S := List.mem_filter.mpr ⟨h_all d0, (hS_iff d0).mpr (Or.inl (reachEN_refl _ _ _))⟩
      rw [hnil] at ha_in; cases ha_in
    · exact fun h => reachEN_symm _ _ h
    · exact fun h1 h2 => reachEN_trans _ _ h1 h2
  have h_in_T1 : countRelClasses (ReachEN T1.e T.n) (darts.filter S) = 1 := by
    apply countRelClasses_eq_one_of_forall (ReachEN T1.e T.n) d0
    · intro x hx
      rcases (hS_iff x).mp (List.mem_filter.mp hx).2 with hdx | hbx
      · exact hdx
      · exact reachEN_trans _ _ h_ab hbx
    · intro hnil
      have ha_in : d0 ∈ darts.filter S := List.mem_filter.mpr ⟨h_all d0, (hS_iff d0).mpr (Or.inl (reachEN_refl _ _ _))⟩
      rw [hnil] at ha_in; cases ha_in
    · exact fun h => reachEN_symm _ _ h
    · exact fun h1 h2 => reachEN_trans _ _ h1 h2
  have hnonneg := genusDeficit_nonneg T1 darts h_nodup h_all h_le
  dsimp [genusDeficit] at hgd0 hnonneg
  change (darts.length : Int) + 2 * (countRelClasses (ReachEN T1.e T1.n) darts : Int) -
      ((countOrbits T1.n darts.length darts : Int) + (countOrbits T1.e darts.length darts : Int) +
        (countOrbits T1.f darts.length darts : Int)) ≥ 0 at hnonneg
  have hC_eq : countRelClasses (ReachEN T1.e T1.n) darts = countRelClasses (ReachEN T.e T.n) darts := by
    change countRelClasses (ReachEN T1.e T.n) darts = countRelClasses (ReachEN T.e T.n) darts
    rw [hpart1, hpart0, h_out_eq, h_in_T, h_in_T1]
  omega

/-! ### Face Orbit Behavior Under `deleteEdgeSubtype` -/

theorem deleteEdgeSubtype_face_step_of_mem {H : _root_.Hypermap} [DecidableEq H.Dart] (d0 : H.Dart)
    {w z : (H.deleteEdgeSubtype d0).Dart} (hwz : H.face.f w.val = z.val) :
    (H.deleteEdgeSubtype d0).face.f w = z := by
  apply Subtype.ext
  let b0 := H.edge.f d0
  let T1f := swapCompRight H.face d0 b0
  have hw_nd0 : w.val ≠ d0 := ne_of_not_mem_pair_left w.property
  have hw_nb0 : w.val ≠ b0 := ne_of_not_mem_pair_right w.property
  have hz_nd0 : z.val ≠ d0 := ne_of_not_mem_pair_left z.property
  have hz_nb0 : z.val ≠ b0 := ne_of_not_mem_pair_right z.property
  have h1 : T1f.f w.val = z.val := by
    dsimp [T1f, swapCompRight]; rw [swapFun_of_ne hw_nd0 hw_nb0]; exact hwz
  have h2 : (bypass T1f d0).f w.val = z.val := by
    rw [bypass_of_ne T1f hw_nd0, h1, if_neg' hz_nd0]
  have h3 : (bypass (bypass T1f d0) b0).f w.val = z.val := by
    rw [bypass_of_ne (bypass T1f d0) hw_nb0, h2, if_neg' hz_nb0]
  exact h3

theorem deleteEdgeSubtype_face_step_cases {H : _root_.Hypermap} [DecidableEq H.Dart] (d0 : H.Dart)
    (w : (H.deleteEdgeSubtype d0).Dart) :
    let b0 := H.edge.f d0
    ((H.deleteEdgeSubtype d0).face.f w).val = H.face.f w.val ∨
    ((H.face.f w.val = d0 ∨ H.face.f w.val = b0) ∧
      (((H.deleteEdgeSubtype d0).face.f w).val = H.face.f d0 ∨
       ((H.deleteEdgeSubtype d0).face.f w).val = H.face.f b0)) := by
  let b0 := H.edge.f d0
  let T1f := swapCompRight H.face d0 b0
  let T2f := bypass T1f d0
  let T3f := bypass T2f b0
  have hw_nd0 : w.val ≠ d0 := ne_of_not_mem_pair_left w.property
  have hw_nb0 : w.val ≠ b0 := ne_of_not_mem_pair_right w.property
  have hT1w : T1f.f w.val = H.face.f w.val := by
    dsimp [T1f, swapCompRight]; rw [swapFun_of_ne hw_nd0 hw_nb0]
  have hT1d0 : T1f.f d0 = H.face.f b0 := by dsimp [T1f, swapCompRight]; rw [swapFun_left]
  have hT1b0 : T1f.f b0 = H.face.f d0 := by dsimp [T1f, swapCompRight]; rw [swapFun_right]
  change T3f.f w.val = H.face.f w.val ∨
    ((H.face.f w.val = d0 ∨ H.face.f w.val = b0) ∧
      (T3f.f w.val = H.face.f d0 ∨ T3f.f w.val = H.face.f b0))
  dsimp [T3f]; rw [bypass_of_ne T2f hw_nb0]
  dsimp [T2f]; rw [bypass_of_ne T1f hw_nd0, hT1w]
  by_cases hdb : d0 = b0
  · by_cases hwd : H.face.f w.val = d0
    · have hfd0_ne : H.face.f d0 ≠ d0 := fun h =>
        hw_nd0 (perm_f_inj' H.face (hwd.trans h.symm))
      have hT1d0_eq : T1f.f d0 = H.face.f d0 := by rw [hT1d0, ← hdb]
      have hne_b0 : H.face.f d0 ≠ b0 := by rw [← hdb]; exact hfd0_ne
      rw [if_pos' hwd, hT1d0_eq, if_neg' hne_b0]
      exact Or.inr ⟨Or.inl hwd, Or.inl rfl⟩
    · have hwb : H.face.f w.val ≠ b0 := by rw [← hdb]; exact hwd
      rw [if_neg' hwd, if_neg' hwb]
      exact Or.inl rfl
  · have hT2b0 : T2f.f b0 = H.face.f d0 ∨ T2f.f b0 = H.face.f b0 := by
      dsimp [T2f]; rw [bypass_of_ne T1f (fun h => hdb h.symm), hT1b0]
      by_cases hfd0 : H.face.f d0 = d0
      · rw [if_pos' hfd0, hT1d0]; exact Or.inr rfl
      · rw [if_neg' hfd0]; exact Or.inl rfl
    by_cases hwd : H.face.f w.val = d0
    · rw [if_pos' hwd, hT1d0]
      by_cases hfb : H.face.f b0 = b0
      · rw [if_pos' hfb]; exact Or.inr ⟨Or.inl hwd, hT2b0⟩
      · rw [if_neg' hfb]; exact Or.inr ⟨Or.inl hwd, Or.inr rfl⟩
    · rw [if_neg' hwd]
      by_cases hwb : H.face.f w.val = b0
      · rw [if_pos' hwb]; exact Or.inr ⟨Or.inr hwb, hT2b0⟩
      · rw [if_neg' hwb]; exact Or.inl rfl

theorem sameOrbit_deleteEdge_face_reach_pair {H : _root_.Hypermap} [DecidableEq H.Dart] (d0 : H.Dart)
    (u : (H.deleteEdgeSubtype d0).Dart)
    (hOrb : SameOrbit H.face d0 u.val ∨ SameOrbit H.face (H.edge.f d0) u.val) :
    (∃ (hx : ¬ H.face.f d0 ∈ [d0, H.edge.f d0]),
      SameOrbit (H.deleteEdgeSubtype d0).face ⟨H.face.f d0, hx⟩ u) ∨
    (∃ (hy : ¬ H.face.f (H.edge.f d0) ∈ [d0, H.edge.f d0]),
      SameOrbit (H.deleteEdgeSubtype d0).face ⟨H.face.f (H.edge.f d0), hy⟩ u) := by
  let b0 := H.edge.f d0
  have hex : ∃ k : Nat, 1 ≤ k ∧ (Perm.iter H.face k d0 = u.val ∨ Perm.iter H.face k b0 = u.val) := by
    have hk0 : ∀ p0 ∈ [d0, b0], ∀ k, Perm.iter H.face k p0 = u.val → 1 ≤ k := by
      intro p0 hp0 k hk
      cases k with
      | zero => exact absurd (hk.symm ▸ hp0) u.property
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    rcases hOrb with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, hk0 d0 (List.Mem.head _) k hk, Or.inl hk⟩
    · exact ⟨k, hk0 b0 (List.Mem.tail _ (List.Mem.head _)) k hk, Or.inr hk⟩
  rcases hex with ⟨k0, hk0⟩
  rcases exists_min_nat (P := fun k => 1 ≤ k ∧ (Perm.iter H.face k d0 = u.val ∨ Perm.iter H.face k b0 = u.val))
    k0 hk0 with ⟨m, ⟨hm1, hmEq⟩, hmin⟩
  have hind : ∀ len : Nat, ∀ z : (H.deleteEdgeSubtype d0).Dart,
      (1 ≤ len ∧ (Perm.iter H.face len d0 = z.val ∨ Perm.iter H.face len b0 = z.val)) →
      (∀ t, t < len → ¬ (1 ≤ t ∧ (Perm.iter H.face t d0 = z.val ∨ Perm.iter H.face t b0 = z.val))) →
      (∃ (hx : ¬ H.face.f d0 ∈ [d0, b0]),
        SameOrbit (H.deleteEdgeSubtype d0).face ⟨H.face.f d0, hx⟩ z) ∨
      (∃ (hy : ¬ H.face.f b0 ∈ [d0, b0]),
        SameOrbit (H.deleteEdgeSubtype d0).face ⟨H.face.f b0, hy⟩ z) := by
    intro len
    induction len using Nat.strongRecOn with
    | ind len ih =>
      intro z ⟨hlen1, hzEq⟩ hzMin
      rcases Nat.eq_or_lt_of_le hlen1 with rfl | hgt1
      · rcases hzEq with h1 | h1
        · left
          have h1' : H.face.f d0 = z.val := h1
          have hmem : ¬ H.face.f d0 ∈ [d0, b0] := by rw [h1']; exact z.property
          refine ⟨hmem, 0, Subtype.ext ?_⟩; exact h1
        · right
          have h1' : H.face.f b0 = z.val := h1
          have hmem : ¬ H.face.f b0 ∈ [d0, b0] := by rw [h1']; exact z.property
          refine ⟨hmem, 0, Subtype.ext ?_⟩; exact h1
      · let prevLen := len - 1
        have hprev_ge : 1 ≤ prevLen := by omega
        have hprev_lt : prevLen < len := by omega
        have hstep_branch : ∀ p0 ∈ [d0, b0], Perm.iter H.face len p0 = z.val →
            (∃ (hx : ¬ H.face.f d0 ∈ [d0, b0]),
              SameOrbit (H.deleteEdgeSubtype d0).face ⟨H.face.f d0, hx⟩ z) ∨
            (∃ (hy : ¬ H.face.f b0 ∈ [d0, b0]),
              SameOrbit (H.deleteEdgeSubtype d0).face ⟨H.face.f b0, hy⟩ z) := by
          intro p0 hp0 hp0_eq
          let w := Perm.iter H.face prevLen p0
          have hw_not : ¬ w ∈ [d0, b0] := by
            intro hw_in
            have hdiff : ∃ t, 1 ≤ t ∧ t < len ∧ (Perm.iter H.face t d0 = z.val ∨ Perm.iter H.face t b0 = z.val) := by
              have hw_to_z : H.face.f w = z.val := by
                have hlen_succ : len = prevLen + 1 := by omega
                rw [hlen_succ, perm_iter_succ_left] at hp0_eq
                exact hp0_eq
              rcases eq_or_eq_of_mem_pair hw_in with rfl | hwb
              · exact ⟨1, Nat.le_refl 1, hgt1, Or.inl hw_to_z⟩
              · rw [hwb] at hw_to_z
                exact ⟨1, Nat.le_refl 1, hgt1, Or.inr hw_to_z⟩
            rcases hdiff with ⟨t, ht1, htlt, hteq⟩
            exact hzMin t htlt ⟨ht1, hteq⟩
          let w' : (H.deleteEdgeSubtype d0).Dart := ⟨w, hw_not⟩
          have hw_eq : Perm.iter H.face prevLen d0 = w'.val ∨ Perm.iter H.face prevLen b0 = w'.val := by
            rcases eq_or_eq_of_mem_pair hp0 with rfl | hp0b
            · exact Or.inl rfl
            · rw [← hp0b]; exact Or.inr rfl
          have hw_min : ∀ t, t < prevLen →
              ¬ (1 ≤ t ∧ (Perm.iter H.face t d0 = w'.val ∨ Perm.iter H.face t b0 = w'.val)) := by
            intro t ht ⟨ht1, hteq⟩
            have hwz : H.face.f w = z.val := by
              have hlen_succ : len = prevLen + 1 := by omega
              rw [hlen_succ, perm_iter_succ_left] at hp0_eq
              exact hp0_eq
            have hstep' : ∀ q0, Perm.iter H.face t q0 = w → Perm.iter H.face (t + 1) q0 = z.val := by
              intro q0 hq0; rw [perm_iter_succ_left, hq0, hwz]
            apply hzMin (t + 1) (by omega)
            refine ⟨by omega, ?_⟩
            rcases hteq with h1 | h2
            · exact Or.inl (hstep' d0 h1)
            · exact Or.inr (hstep' b0 h2)
          have hw_res := ih prevLen hprev_lt w' ⟨hprev_ge, hw_eq⟩ hw_min
          have hwz' : (H.deleteEdgeSubtype d0).face.f w' = z :=
            deleteEdgeSubtype_face_step_of_mem d0 (by
              have hlen_succ : len = prevLen + 1 := by omega
              rw [hlen_succ, perm_iter_succ_left] at hp0_eq; exact hp0_eq)
          rcases hw_res with ⟨hx, horb⟩ | ⟨hy, horb⟩
          · exact Or.inl ⟨hx, sameOrbit_trans _ horb (sameOrbit_step _ hwz')⟩
          · exact Or.inr ⟨hy, sameOrbit_trans _ horb (sameOrbit_step _ hwz')⟩
        rcases hzEq with h1 | h1
        · exact hstep_branch d0 (List.Mem.head _) h1
        · exact hstep_branch b0 (List.Mem.tail _ (List.Mem.head _)) h1
  exact hind m u ⟨hm1, hmEq⟩ hmin

theorem sameOrbit_deleteEdge_face_of_bridge {H : _root_.Hypermap} [DecidableEq H.Dart] (d0 : H.Dart)
    (h_bridge : SameOrbit H.face d0 (H.edge.f d0)) (darts : List H.Dart) (h_all : ∀ x, x ∈ darts)
    {u v : (H.deleteEdgeSubtype d0).Dart}
    (h : SameOrbit (H.deleteEdgeSubtype d0).face u v) :
    SameOrbit H.face u.val v.val := by
  have hStep : ∀ w : (H.deleteEdgeSubtype d0).Dart,
      SameOrbit H.face w.val ((H.deleteEdgeSubtype d0).face.f w).val := by
    intro w
    rcases deleteEdgeSubtype_face_step_cases d0 w with heq | ⟨h1 | h1, h2 | h2⟩
    · rw [heq]; exact sameOrbit_step H.face rfl
    · rw [h2]; exact sameOrbit_trans H.face (sameOrbit_step H.face h1) (sameOrbit_step H.face rfl)
    · rw [h2]; exact sameOrbit_trans H.face (sameOrbit_step H.face h1)
        (sameOrbit_trans H.face h_bridge (sameOrbit_step H.face rfl))
    · rw [h2]; exact sameOrbit_trans H.face (sameOrbit_step H.face h1)
        (sameOrbit_trans H.face (sameOrbit_symm_of_complete H.face darts h_all h_bridge)
          (sameOrbit_step H.face rfl))
    · rw [h2]; exact sameOrbit_trans H.face (sameOrbit_step H.face h1) (sameOrbit_step H.face rfl)
  have hiter : ∀ (k : Nat) (w : (H.deleteEdgeSubtype d0).Dart),
      SameOrbit H.face w.val (Perm.iter (H.deleteEdgeSubtype d0).face k w).val := by
    intro k
    induction k with
    | zero => intro w; exact sameOrbit_refl H.face w.val
    | succ m ih =>
      intro w
      rw [perm_iter_succ_right]
      exact sameOrbit_trans H.face (hStep w) (ih _)
  rcases h with ⟨k, rfl⟩
  exact hiter k u

theorem sameOrbit_deleteEdge_cycle_join {H : _root_.Hypermap} [DecidableEq H.Dart]
    (d0 : H.Dart) (darts : List H.Dart) (h_all : ∀ x, x ∈ darts)
    (h_nonbridge : ¬ SameOrbit H.face d0 (H.edge.f d0))
    (hx : ¬ H.face.f d0 ∈ [d0, H.edge.f d0])
    (hy : ¬ H.face.f (H.edge.f d0) ∈ [d0, H.edge.f d0]) :
    SameOrbit (H.deleteEdgeSubtype d0).face ⟨H.face.f d0, hx⟩ ⟨H.face.f (H.edge.f d0), hy⟩ := by
  let b0 := H.edge.f d0
  let x1 := H.face.f d0
  let y1 := H.face.f b0
  have hReachD0 : SameOrbit H.face x1 d0 :=
    sameOrbit_symm_of_complete H.face darts h_all (sameOrbit_step H.face rfl)
  rcases hReachD0 with ⟨k0, hk0⟩
  rcases exists_min_nat (P := fun k => Perm.iter H.face k x1 = d0) k0 hk0 with ⟨m, hmEq, hmMin⟩
  have hm_ge : 1 ≤ m := by
    cases m with
    | zero =>
      have hx_mem : x1 ∈ [d0, b0] := by change x1 = d0 at hmEq; rw [hmEq]; exact List.Mem.head _
      exact absurd hx_mem hx
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hprefix_sub : ∀ t : Nat, t < m → ¬ Perm.iter H.face t x1 ∈ [d0, b0] := by
    intro t ht hmem
    rcases eq_or_eq_of_mem_pair hmem with h1 | h2'
    · exact hmMin t ht h1
    · have hdx : SameOrbit H.face d0 (Perm.iter H.face t x1) :=
        sameOrbit_trans H.face (sameOrbit_step H.face rfl) ⟨t, rfl⟩
      rw [h2'] at hdx
      exact h_nonbridge hdx
  have hprefix_orb : ∀ t : Nat, ∀ ht : t < m,
      SameOrbit (H.deleteEdgeSubtype d0).face ⟨x1, hx⟩ ⟨Perm.iter H.face t x1, hprefix_sub t ht⟩ := by
    intro t
    induction t with
    | zero => intro _; exact sameOrbit_refl _ _
    | succ s ih =>
      intro hs
      have ih_s := ih (Nat.lt_trans (Nat.lt_succ_self s) hs)
      have hstep := deleteEdgeSubtype_face_step_of_mem d0
        (w := ⟨Perm.iter H.face s x1, hprefix_sub s (Nat.lt_trans (Nat.lt_succ_self s) hs)⟩)
        (z := ⟨Perm.iter H.face (s + 1) x1, hprefix_sub (s + 1) hs⟩)
        (perm_iter_succ_left H.face s x1).symm
      exact sameOrbit_trans _ ih_s (sameOrbit_step _ hstep)
  let xp_not := hprefix_sub (m - 1) (by omega)
  let xp' : (H.deleteEdgeSubtype d0).Dart := ⟨Perm.iter H.face (m - 1) x1, xp_not⟩
  have horb_xp : SameOrbit (H.deleteEdgeSubtype d0).face ⟨x1, hx⟩ xp' := hprefix_orb (m - 1) (by omega)
  have hfxp : H.face.f xp'.val = d0 := by
    change H.face.f (Perm.iter H.face (m - 1) x1) = d0
    have hsuc : m = (m - 1) + 1 := by omega
    rw [hsuc, perm_iter_succ_left] at hmEq
    exact hmEq
  have hstep_end : (H.deleteEdgeSubtype d0).face.f xp' = ⟨y1, hy⟩ := by
    apply Subtype.ext
    let T1f := swapCompRight H.face d0 b0
    let T2f := bypass T1f d0
    have hxp_nd0 : xp'.val ≠ d0 := ne_of_not_mem_pair_left xp_not
    have hxp_nb0 : xp'.val ≠ b0 := ne_of_not_mem_pair_right xp_not
    have hy1_nb0 : y1 ≠ b0 := ne_of_not_mem_pair_right hy
    have h1 : T1f.f xp'.val = d0 := by
      dsimp [T1f, swapCompRight]; rw [swapFun_of_ne hxp_nd0 hxp_nb0]; exact hfxp
    have h2 : T2f.f xp'.val = y1 := by
      rw [bypass_of_ne T1f hxp_nd0, h1, if_pos' rfl]
      dsimp [T1f, swapCompRight]; rw [swapFun_left]
    change (bypass T2f b0).f xp'.val = y1
    rw [bypass_of_ne T2f hxp_nb0, h2, if_neg' hy1_nb0]
  exact sameOrbit_trans _ horb_xp (sameOrbit_step _ hstep_end)

theorem sameOrbit_deleteEdge_face_iff_nonbridge {H : _root_.Hypermap} [DecidableEq H.Dart]
    (d0 : H.Dart) (darts : List H.Dart) (h_all : ∀ x, x ∈ darts)
    (h_nonbridge : ¬ SameOrbit H.face d0 (H.edge.f d0))
    (u v : (H.deleteEdgeSubtype d0).Dart) :
    SameOrbit (H.deleteEdgeSubtype d0).face u v ↔
      SameOrbit H.face u.val v.val ∨
      (SameOrbit H.face u.val d0 ∧ SameOrbit H.face v.val (H.edge.f d0)) ∨
      (SameOrbit H.face u.val (H.edge.f d0) ∧ SameOrbit H.face v.val d0) := by
  let b0 := H.edge.f d0
  let M : H.Dart → H.Dart → Prop := fun a b =>
    SameOrbit H.face a b ∨
    (SameOrbit H.face a d0 ∧ SameOrbit H.face b b0) ∨
    (SameOrbit H.face a b0 ∧ SameOrbit H.face b d0)
  have hM_refl : ∀ a, M a a := fun a => Or.inl (sameOrbit_refl H.face a)
  have hM_trans : ∀ {a b c}, M a b → M b c → M a c := by
    intro a b c hab hbc
    have hsym := @sameOrbit_symm_of_complete _ _ H.face darts h_all
    rcases hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hbc with h' | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inl (sameOrbit_trans H.face h h')
    · exact Or.inr (Or.inl ⟨sameOrbit_trans H.face h h1', h2'⟩)
    · exact Or.inr (Or.inr ⟨sameOrbit_trans H.face h h1', h2'⟩)
    · exact Or.inr (Or.inl ⟨h1, sameOrbit_trans H.face (hsym h') h2⟩)
    · exact absurd (sameOrbit_trans H.face (hsym h1') h2) h_nonbridge
    · exact Or.inl (sameOrbit_trans H.face h1 (hsym h2'))
    · exact Or.inr (Or.inr ⟨h1, sameOrbit_trans H.face (hsym h') h2⟩)
    · exact Or.inl (sameOrbit_trans H.face h1 (hsym h2'))
    · exact absurd (sameOrbit_trans H.face (hsym h2) h1') h_nonbridge
  have hsymm_H' : ∀ x y : (H.deleteEdgeSubtype d0).Dart,
      SameOrbit (H.deleteEdgeSubtype d0).face x y → SameOrbit (H.deleteEdgeSubtype d0).face y x := by
    intro x y h
    exact sameOrbit_symm_of_complete _ (filterExcise darts [d0, b0])
      (fun z => mem_filterExcise darts [d0, b0] z (h_all z.val)) h
  constructor
  · intro h
    have hsym := @sameOrbit_symm_of_complete _ _ H.face darts h_all
    have hStepM : ∀ w : (H.deleteEdgeSubtype d0).Dart,
        M w.val ((H.deleteEdgeSubtype d0).face.f w).val := by
      intro w
      rcases deleteEdgeSubtype_face_step_cases d0 w with heq | ⟨h1 | h1, h2 | h2⟩
      · exact Or.inl (by rw [heq]; exact sameOrbit_step H.face rfl)
      · exact Or.inl (by rw [h2]; exact sameOrbit_trans H.face (sameOrbit_step H.face h1) (sameOrbit_step H.face rfl))
      · exact Or.inr (Or.inl ⟨sameOrbit_step H.face h1, by rw [h2]; exact hsym (sameOrbit_step H.face rfl)⟩)
      · exact Or.inr (Or.inr ⟨sameOrbit_step H.face h1, by rw [h2]; exact hsym (sameOrbit_step H.face rfl)⟩)
      · exact Or.inl (by rw [h2]; exact sameOrbit_trans H.face (sameOrbit_step H.face h1) (sameOrbit_step H.face rfl))
    have hiterM : ∀ (k : Nat) (w : (H.deleteEdgeSubtype d0).Dart),
        M w.val (Perm.iter (H.deleteEdgeSubtype d0).face k w).val := by
      intro k
      induction k with
      | zero => intro w; exact hM_refl w.val
      | succ m ih =>
        intro w
        rw [perm_iter_succ_right]
        exact hM_trans (hStepM w) (ih _)
    rcases h with ⟨k, rfl⟩
    exact hiterM k u
  · intro hM
    have hsym := @sameOrbit_symm_of_complete _ _ H.face darts h_all
    by_cases hU_hit : SameOrbit H.face d0 u.val ∨ SameOrbit H.face b0 u.val
    · have hV_hit : SameOrbit H.face d0 v.val ∨ SameOrbit H.face b0 v.val := by
        rcases hM with huv | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hU_hit.elim (fun h => Or.inl (sameOrbit_trans H.face h huv))
                            (fun h => Or.inr (sameOrbit_trans H.face h huv))
        · exact Or.inr (hsym h2)
        · exact Or.inl (hsym h2)
      rcases sameOrbit_deleteEdge_face_reach_pair d0 u hU_hit with ⟨hxU, horbU⟩ | ⟨hyU, horbU⟩ <;>
      rcases sameOrbit_deleteEdge_face_reach_pair d0 v hV_hit with ⟨hxV, horbV⟩ | ⟨hyV, horbV⟩
      · exact sameOrbit_trans _ (hsymm_H' _ _ horbU) horbV
      · exact sameOrbit_trans _ (hsymm_H' _ _ horbU)
          (sameOrbit_trans _ (sameOrbit_deleteEdge_cycle_join d0 darts h_all h_nonbridge hxU hyV) horbV)
      · have hjoin := sameOrbit_deleteEdge_cycle_join d0 darts h_all h_nonbridge hxV hyU
        exact sameOrbit_trans _ (hsymm_H' _ _ horbU) (sameOrbit_trans _ (hsymm_H' _ _ hjoin) horbV)
      · exact sameOrbit_trans _ (hsymm_H' _ _ horbU) horbV
    · have huv : SameOrbit H.face u.val v.val := by
        rcases hM with h | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h
        · exact absurd (Or.inl (hsym h1)) hU_hit
        · exact absurd (Or.inr (hsym h1)) hU_hit
      rcases huv with ⟨k, hk⟩
      have hind : ∀ t : Nat, ∀ a : (H.deleteEdgeSubtype d0).Dart,
          (¬ SameOrbit H.face d0 a.val ∧ ¬ SameOrbit H.face b0 a.val) →
          ∃ hw : ¬ Perm.iter H.face t a.val ∈ [d0, b0],
            SameOrbit (H.deleteEdgeSubtype d0).face a ⟨Perm.iter H.face t a.val, hw⟩ := by
        intro t
        induction t with
        | zero => intro a _; exact ⟨a.property, sameOrbit_refl _ _⟩
        | succ s ih =>
          intro a ⟨ha1, ha2⟩
          rcases ih a ⟨ha1, ha2⟩ with ⟨hs_not, horb_s⟩
          have hs1_not : ¬ Perm.iter H.face (s + 1) a.val ∈ [d0, b0] := by
            intro hmem
            have hstep : SameOrbit H.face a.val (Perm.iter H.face (s + 1) a.val) := ⟨s + 1, rfl⟩
            rcases eq_or_eq_of_mem_pair hmem with h1 | h2'
            · exact ha1 (hsym ⟨s + 1, h1⟩)
            · exact ha2 (hsym ⟨s + 1, h2'⟩)
          have hf := deleteEdgeSubtype_face_step_of_mem d0
            (w := ⟨Perm.iter H.face s a.val, hs_not⟩)
            (z := ⟨Perm.iter H.face (s + 1) a.val, hs1_not⟩)
            (perm_iter_succ_left H.face s a.val).symm
          exact ⟨hs1_not, sameOrbit_trans _ horb_s (sameOrbit_step _ hf)⟩
      rcases hind k u ⟨fun h => hU_hit (Or.inl h), fun h => hU_hit (Or.inr h)⟩ with ⟨_, horb⟩
      simpa [hk] using horb

end DeleteEdgeFacts

/-! ## 2. Part A: Weak 4-Coloring of Arbitrary Planar Hypermaps (`planar_four_color_of_nonbridge`) -/

def swapTwoColors (k1 k2 c : Color) : Color :=
  if c = k1 then k2 else if c = k2 then k1 else c

theorem swapTwoColors_right (k1 k2 : Color) : swapTwoColors k1 k2 k2 = k1 := by
  dsimp [swapTwoColors]
  by_cases h : k2 = k1
  · rw [if_pos' h, h]
  · rw [if_neg' h, if_pos' rfl]

theorem swapTwoColors_inj {k1 k2 a b : Color} (h : swapTwoColors k1 k2 a = swapTwoColors k1 k2 b) :
    a = b := by
  cases k1 <;> cases k2 <;> cases a <;> cases b <;> simp_all [swapTwoColors]

theorem sameOrbit_face_const {H : _root_.Hypermap} {col : H.Dart → Color}
    (hface : ∀ d, col (H.face.f d) = col d) {x y : H.Dart} (h : SameOrbit H.face x y) :
    col y = col x := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => rfl
  | succ m ih => rw [perm_iter_succ_left, hface, ih]

/-- **Planar Weak 4-Coloring Theorem:** Every finite complete planar hypermap (possibly with
    bridges and multiple connected components) admits a 4-coloring that is constant on every
    face and proper across every non-bridge edge. -/
theorem planar_four_color_of_nonbridge :
    ∀ (n : Nat) (H : _root_.Hypermap) [DecidableEq H.Dart] (darts : List H.Dart),
      darts.length ≤ n →
      Math.IsCompleteDarts H darts →
      Math.IsPlanar H darts →
      ∃ col : H.Dart → Color,
        (∀ d, col (H.face.f d) = col d) ∧
        (∀ d, H.sameFace d (H.edge.f d) darts.length = false → col (H.edge.f d) ≠ col d) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H _ darts hlen hcomp hplanar
    rcases hcomp with ⟨hnodup, hall, hne⟩
    have hplanar_bool : H.isPlanar darts.length darts = true := hplanar
    by_cases hBL : H.isBridgeless darts
    · obtain ⟨fc⟩ := Math.four_color_theorem H darts ⟨hnodup, hall, hne⟩ hplanar hBL
      exact ⟨fc.color, fc.face_invariant, fun d _ => fc.edge_proper d⟩
    · have hBridgeEx : ∃ d0 ∈ darts, H.sameFace d0 (H.edge.f d0) darts.length = true := by
        apply Classical.byContradiction
        intro hno
        apply hBL
        intro d hd
        cases hbr : H.isBridge d darts.length
        · rfl
        · exfalso; exact hno ⟨d, hd, hbr⟩
      rcases hBridgeEx with ⟨d0, hd0, hSameFace⟩
      let b0 := H.edge.f d0
      have hSameOrb : SameOrbit H.face d0 b0 :=
        (sameFace_iff_sameOrbit darts hall).mp hSameFace
      have hd0_ne : H.edge.f d0 ≠ d0 :=
        ((eulerChar_le_two_mul_numComponents H darts hnodup hall (Nat.le_refl _)).2.mp hplanar_bool).2 d0
      let H' := H.deleteEdgeSubtype d0
      let darts' := filterExcise darts [d0, b0]
      have hnodup' : darts'.Nodup := filterExcise_nodup darts [d0, b0] hnodup
      have hall' : ∀ x : H'.Dart, x ∈ darts' := fun x => mem_filterExcise darts [d0, b0] x (hall x.val)
      have hlt_len : darts'.length < darts.length :=
        filterExcise_length_lt darts [d0, b0] hd0 (List.Mem.head _)
      by_cases hnil' : darts' = []
      · refine ⟨fun _ => Color.c0, fun _ => rfl, fun d hd_nb => ?_⟩
        exfalso
        have hd_mem : d ∈ [d0, b0] := by
          apply Classical.byContradiction
          intro hnot
          have := hall' ⟨d, hnot⟩
          rw [hnil'] at this
          cases this
        have hBridge_d : SameOrbit H.face d (H.edge.f d) := by
          rcases eq_or_eq_of_mem_pair hd_mem with rfl | hdb
          · exact hSameOrb
          · subst hdb
            rw [H.edge_involution d0]
            exact sameOrbit_symm_of_complete H.face darts hall hSameOrb
        have htrue : H.sameFace d (H.edge.f d) darts.length = true :=
          (sameFace_iff_sameOrbit darts hall).mpr hBridge_d
        rw [htrue] at hd_nb
        cases hd_nb
      · have hplanar' : Math.IsPlanar H' darts' :=
          deleteEdgeSubtype_isPlanar H darts hnodup hall (Nat.le_refl _) hplanar_bool d0 hd0_ne
            darts' hnodup' hall' (Nat.le_refl _)
        rcases ih darts'.length (by omega) H' darts' (Nat.le_refl _) ⟨hnodup', hall', hnil'⟩ hplanar' with
          ⟨col', hcol'_face, hcol'_edge⟩
        have hnot_reach_ab : ¬ ReachEN (uncoupleEdge H.hypermapToTriple d0 b0).e H.node d0 b0 :=
          not_reachEN_uncouple_of_planar_bridge H darts hnodup hall hplanar_bool d0 hSameOrb
        let x1 := H.face.f d0
        let y1 := H.face.f b0
        have lift_edge : ∀ (x : H'.Dart) (hne_edge : H.sameFace x.val (H.edge.f x.val) darts.length = false),
            col' (H'.edge.f x) ≠ col' x := by
          intro x hne_edge
          apply hcol'_edge x
          cases hb : H'.sameFace x (H'.edge.f x) darts'.length
          · rfl
          · exfalso
            have hso' : SameOrbit H'.face x (H'.edge.f x) :=
              (sameFace_iff_sameOrbit darts' hall').mp hb
            have hso := sameOrbit_deleteEdge_face_of_bridge d0 hSameOrb darts hall hso'
            rw [deleteEdgeSubtype_edge_val H d0 x] at hso
            have htrue : H.sameFace x.val (H.edge.f x.val) darts.length = true :=
              (sameFace_iff_sameOrbit darts hall).mpr hso
            rw [htrue] at hne_edge; cases hne_edge
        have hlift_from_col' : ∀ (col_adj : H'.Dart → Color) (col0 : Color),
            (∀ u, col_adj (H'.face.f u) = col_adj u) →
            (∀ u, H.sameFace u.val (H.edge.f u.val) darts.length = false → col_adj (H'.edge.f u) ≠ col_adj u) →
            (∀ u : H'.Dart, SameOrbit H.face d0 u.val → col_adj u = col0) →
            ∃ col : H.Dart → Color,
              (∀ d, col (H.face.f d) = col d) ∧
              (∀ d, H.sameFace d (H.edge.f d) darts.length = false → col (H.edge.f d) ≠ col d) := by
          intro col_adj col0 hca_face hca_edge hca_orb
          let col : H.Dart → Color := fun z =>
            if hz : z ∈ [d0, b0] then col0 else col_adj ⟨z, hz⟩
          refine ⟨col, fun d => ?_, fun d hd_nb => ?_⟩
          · by_cases hd_in : d ∈ [d0, b0] <;> by_cases hf_in : H.face.f d ∈ [d0, b0]
            · simp only [col, dif_pos' hf_in, dif_pos' hd_in]
            · have hso_d0 : SameOrbit H.face d0 (H.face.f d) := by
                rcases eq_or_eq_of_mem_pair hd_in with rfl | hdb
                · exact sameOrbit_step H.face rfl
                · subst hdb; exact sameOrbit_trans H.face hSameOrb (sameOrbit_step H.face rfl)
              have hEq := hca_orb ⟨H.face.f d, hf_in⟩ hso_d0
              dsimp only [col]; rw [dif_neg' hf_in, dif_pos' hd_in, hEq]
            · have hso_d0 : SameOrbit H.face d0 d := by
                have hso_fd0 : SameOrbit H.face d0 (H.face.f d) := by
                  rcases eq_or_eq_of_mem_pair hf_in with h1 | h2'
                  · rw [h1]; exact sameOrbit_refl H.face d0
                  · rw [h2']; exact hSameOrb
                exact sameOrbit_trans H.face hso_fd0
                  (sameOrbit_symm_of_complete H.face darts hall (sameOrbit_step H.face rfl))
              have hEq := hca_orb ⟨d, hd_in⟩ hso_d0
              dsimp only [col]; rw [dif_pos' hf_in, dif_neg' hd_in, hEq]
            · have hf_step := deleteEdgeSubtype_face_step_of_mem d0 (w := ⟨d, hd_in⟩) (z := ⟨H.face.f d, hf_in⟩) rfl
              have heq := hca_face ⟨d, hd_in⟩
              rw [hf_step] at heq
              dsimp only [col]; rw [dif_neg' hf_in, dif_neg' hd_in]; exact heq
          · have hnot_d0b0 : ¬ d ∈ [d0, b0] := by
              intro hmem
              have hso : SameOrbit H.face d (H.edge.f d) := by
                rcases eq_or_eq_of_mem_pair hmem with rfl | hdb
                · exact hSameOrb
                · subst hdb; rw [H.edge_involution d0]
                  exact sameOrbit_symm_of_complete H.face darts hall hSameOrb
              have ht := (sameFace_iff_sameOrbit darts hall).mpr hso
              rw [ht] at hd_nb; cases hd_nb
            have he_not : ¬ H.edge.f d ∈ [d0, b0] := by
              intro hmem
              apply hnot_d0b0
              rcases eq_or_eq_of_mem_pair hmem with h1 | h2'
              · have : d = b0 := by calc d = H.edge.f (H.edge.f d) := (H.edge_involution d).symm
                    _ = H.edge.f d0 := congrArg H.edge.f h1
                rw [this]; exact List.Mem.tail _ (List.Mem.head _)
              · have : d = d0 := by calc d = H.edge.f (H.edge.f d) := (H.edge_involution d).symm
                    _ = H.edge.f b0 := congrArg H.edge.f h2'
                    _ = d0 := H.edge_involution d0
                rw [this]; exact List.Mem.head _
            dsimp only [col]; rw [dif_neg' he_not, dif_neg' hnot_d0b0]
            have hed : H'.edge.f ⟨d, hnot_d0b0⟩ = ⟨H.edge.f d, he_not⟩ :=
              Subtype.ext (deleteEdgeSubtype_edge_val H d0 ⟨d, hnot_d0b0⟩)
            rw [← hed]
            exact hca_edge ⟨d, hnot_d0b0⟩ hd_nb
        by_cases hx1 : x1 ∈ [d0, b0]
        · by_cases hy1 : y1 ∈ [d0, b0]
          · apply hlift_from_col' col' Color.c0 hcol'_face lift_edge
            intro u hu
            exfalso
            rcases sameOrbit_deleteEdge_face_reach_pair d0 u (Or.inl hu) with ⟨hx', _⟩ | ⟨hy', _⟩
            · exact hx' hx1
            · exact hy' hy1
          · apply hlift_from_col' col' (col' ⟨y1, hy1⟩) hcol'_face lift_edge
            intro u hu
            rcases sameOrbit_deleteEdge_face_reach_pair d0 u (Or.inl hu) with ⟨hx', _⟩ | ⟨hy', horb⟩
            · exact absurd hx1 hx'
            · exact sameOrbit_face_const hcol'_face horb
        · by_cases hy1 : y1 ∈ [d0, b0]
          · apply hlift_from_col' col' (col' ⟨x1, hx1⟩) hcol'_face lift_edge
            intro u hu
            rcases sameOrbit_deleteEdge_face_reach_pair d0 u (Or.inl hu) with ⟨hx', horb⟩ | ⟨hy', _⟩
            · exact sameOrbit_face_const hcol'_face horb
            · exact absurd hy1 hy'
          · let x1' : H'.Dart := ⟨x1, hx1⟩
            let y1' : H'.Dart := ⟨y1, hy1⟩
            let k1 := col' x1'
            let k2 := col' y1'
            let inCompY : H'.Dart → Bool := fun z => decide (ReachEN H'.edge H'.node y1' z)
            have hComp_y1 : inCompY y1' = true := decide_eq_true (reachEN_refl _ _ _)
            have hComp_x1 : inCompY x1' = false := by
              cases h : inCompY x1'
              · rfl
              · exfalso
                have hr' : ReachEN H'.edge H'.node y1' x1' := of_decide_eq_true h
                have hr1 := reachEN_deleteEdge_imp_uncouple H d0 hr'
                have hny1 : H.node.f y1 = d0 := by
                  dsimp [y1]; have := node_face_eq_edge H b0; rwa [H.edge_involution] at this
                have hnx1 : H.node.f x1 = b0 := node_face_eq_edge H d0
                have hdy1 : ReachEN (uncoupleEdge H.hypermapToTriple d0 b0).e H.node d0 y1 := by
                  have h1 : ReachEN (uncoupleEdge H.hypermapToTriple d0 b0).e H.node y1 d0 := by
                    rw [← hny1]; exact ⟨WalkEN.step (StepEN.n_fwd y1) (WalkEN.refl _)⟩
                  exact reachEN_symm _ _ h1
                have hxb0 : ReachEN (uncoupleEdge H.hypermapToTriple d0 b0).e H.node x1 b0 := by
                  rw [← hnx1]; exact ⟨WalkEN.step (StepEN.n_fwd x1) (WalkEN.refl _)⟩
                exact hnot_reach_ab (reachEN_trans _ _ hdy1 (reachEN_trans _ _ hr1 hxb0))
            have hComp_edge : ∀ z : H'.Dart, inCompY (H'.edge.f z) = inCompY z := fun z =>
              Bool.eq_iff_iff.mpr (by
                simp only [inCompY, decide_eq_true_eq]
                exact ⟨fun h => reachEN_trans _ _ h (reachEN_symm _ _ ⟨WalkEN.step (StepEN.e_fwd z) (WalkEN.refl _)⟩),
                       fun h => reachEN_trans _ _ h ⟨WalkEN.step (StepEN.e_fwd z) (WalkEN.refl _)⟩⟩)
            have hComp_face : ∀ z : H'.Dart, inCompY (H'.face.f z) = inCompY z := fun z =>
              Bool.eq_iff_iff.mpr (by
                simp only [inCompY, decide_eq_true_eq]
                have hzf : ReachEN H'.edge H'.node z (H'.face.f z) :=
                  sameOrbit_f_imp_reachEN H'.hypermapToTriple (sameOrbit_step H'.face rfl)
                exact ⟨fun h => reachEN_trans _ _ h (reachEN_symm _ _ hzf),
                       fun h => reachEN_trans _ _ h hzf⟩)
            let col_sw : H'.Dart → Color := fun z =>
              if inCompY z then swapTwoColors k1 k2 (col' z) else col' z
            apply hlift_from_col' col_sw k1
            · intro u
              dsimp only [col_sw]
              rw [hComp_face u, hcol'_face u]
            · intro u hu_nb
              dsimp only [col_sw]
              rw [hComp_edge u]
              have hne := lift_edge u hu_nb
              cases inCompY u
              · simpa using hne
              · exact fun h => hne (swapTwoColors_inj h)
            · intro u hu
              dsimp only [col_sw]
              rcases sameOrbit_deleteEdge_face_reach_pair d0 u (Or.inl hu) with ⟨hx', horb⟩ | ⟨hy', horb⟩
              · have huComp : inCompY u = false := by
                  have := sameOrbit_f_imp_reachEN H'.hypermapToTriple horb
                  cases hcu : inCompY u
                  · rfl
                  · exfalso
                    have h1 := of_decide_eq_true hcu
                    have h2 := reachEN_trans _ _ h1 (reachEN_symm _ _ this)
                    have htrue : inCompY x1' = true := decide_eq_true h2
                    rw [hComp_x1] at htrue; cases htrue
                rw [huComp]
                exact sameOrbit_face_const hcol'_face horb
              · have huComp : inCompY u = true := by
                  have := sameOrbit_f_imp_reachEN H'.hypermapToTriple horb
                  exact decide_eq_true (reachEN_trans _ _ (of_decide_eq_true hComp_y1) this)
                rw [huComp]
                have hcy : col' u = k2 := sameOrbit_face_const hcol'_face horb
                rw [hcy]
                exact swapTwoColors_right k1 k2

/-! ## 3. Part B: Planar `W × H` Grid Hypermap (`gridHypermap`) -/

def listFinPair (A B : Nat) : List (Fin A × Fin B) :=
  (listFin A).flatMap (fun a => (listFin B).map (fun b => (a, b)))

theorem mem_listFinPair {A B : Nat} (p : Fin A × Fin B) : p ∈ listFinPair A B := by
  dsimp [listFinPair]
  rw [List.mem_flatMap]
  refine ⟨p.1, mem_listFin p.1, ?_⟩
  rw [List.mem_map]
  exact ⟨p.2, mem_listFin p.2, rfl⟩

theorem nodup_listFinPair (A B : Nat) : (listFinPair A B).Nodup := by
  refine pairwise_ne_flatMap
    (fun a => pairwise_ne_map (fun b1 b2 he => congrArg Prod.snd he) (pairwise_listFin B))
    (fun a1 a2 hne x hx y hy heq => by
      rw [List.mem_map] at hx hy
      rcases hx with ⟨b1, _, rfl⟩
      rcases hy with ⟨b2, _, rfl⟩
      exact hne (congrArg Prod.fst heq))
    (pairwise_listFin A)

theorem length_flatMap_map {α β γ : Type} (ys : List β) (f : α → β → γ) :
    ∀ (xs : List α), (xs.flatMap (fun a => ys.map (f a))).length = xs.length * ys.length
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
               length_flatMap_map ys f xs, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem length_listFin (n : Nat) : (listFin n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [listFin]
    rw [List.length_append, List.length_map, ih]
    rfl

theorem length_listFinPair (A B : Nat) : (listFinPair A B).length = A * B := by
  dsimp [listFinPair]
  rw [length_flatMap_map, length_listFin, length_listFin]

theorem countRelClasses_ge_of_surj {α D : Type} [DecidableEq α]
    (R : D → D → Prop) [DecidableRel R]
    (h_refl : ∀ x, R x x) (h_symm : ∀ {x y}, R x y → R y x) (h_trans : ∀ {x y z}, R x y → R y z → R x z)
    (g : D → α) (hg : ∀ x y, R x y → g x = g y) (l : List D) :
    ∀ (xs : List α), xs.Nodup → (∀ a ∈ xs, ∃ d ∈ l, g d = a) →
      xs.length ≤ Hypermap.countRelClasses R l
  | [], _, _ => Nat.zero_le _
  | a :: as, hnd, hsurj => by
    cases hnd with
    | cons ha_not has =>
      let S : D → Bool := fun d => decide (g d = a)
      have hS : ∀ {x y}, R x y → S x = S y := fun hxy => by
        dsimp [S]; rw [hg _ _ hxy]
      rw [Hypermap.countRelClasses_partition_of_closed R h_refl h_symm h_trans S hS l]
      have hpos : 1 ≤ Hypermap.countRelClasses R (l.filter S) := by
        obtain ⟨da, hda, hga⟩ := hsurj a (List.Mem.head _)
        have hd_flt : da ∈ l.filter S := List.mem_filter.mpr ⟨hda, decide_eq_true hga⟩
        cases hfl : l.filter S with
        | nil => rw [hfl] at hd_flt; cases hd_flt
        | cons x xs => rw [Hypermap.countRelClasses_cons]; omega
      have hrest : as.length ≤ Hypermap.countRelClasses R (l.filter (fun d => !S d)) := by
        apply countRelClasses_ge_of_surj R h_refl h_symm h_trans g hg _ as has
        intro b hb
        obtain ⟨db, hdb, hgb⟩ := hsurj b (List.Mem.tail a hb)
        have hba : g db ≠ a := fun heq => ha_not b hb (hgb.symm.trans heq).symm
        exact ⟨db, List.mem_filter.mpr ⟨hdb, by dsimp [S]; simp [hba]⟩, hgb⟩
      simp only [List.length_cons]
      omega

/-- Directed darts of a `W × H` pixel grid hypermap. -/
inductive GridDart (W H : Nat) : Type
  | right (x : Fin W) (y : Fin (H + 1)) : GridDart W H
  | up    (x : Fin (W + 1)) (y : Fin H) : GridDart W H
  | left  (x : Fin W) (y : Fin (H + 1)) : GridDart W H
  | down  (x : Fin (W + 1)) (y : Fin H) : GridDart W H
  deriving DecidableEq

def GridDart.edgeFun {W H : Nat} : GridDart W H → GridDart W H
  | .right x y => .left x y
  | .left x y => .right x y
  | .up x y => .down x y
  | .down x y => .up x y

theorem GridDart.edgeFun_invol {W H : Nat} (d : GridDart W H) :
    d.edgeFun.edgeFun = d := by
  cases d <;> rfl

theorem GridDart.edgeFun_ne {W H : Nat} (d : GridDart W H) :
    d.edgeFun ≠ d := by
  cases d <;> intro h <;> cases h

def GridDart.faceFun (W H : Nat) (hW : 0 < W) (hH : 0 < H) : GridDart W H → GridDart W H
  | .right x y =>
    have hyLt : y.val < H + 1 := y.isLt
    if hy : y.val < H then
      .up ⟨x.val + 1, by have := x.isLt; omega⟩ ⟨y.val, hy⟩
    else if hx : x.val + 1 < W then
      .right ⟨x.val + 1, hx⟩ y
    else
      .down ⟨W, Nat.lt_succ_self W⟩ ⟨H - 1, by omega⟩
  | .up x y =>
    have hxLt : x.val < W + 1 := x.isLt
    if hx : 0 < x.val then
      .left ⟨x.val - 1, by omega⟩ ⟨y.val + 1, by have := y.isLt; omega⟩
    else if hy : y.val + 1 < H then
      .up x ⟨y.val + 1, hy⟩
    else
      .right ⟨0, hW⟩ ⟨H, Nat.lt_succ_self H⟩
  | .left x y =>
    have hyLt : y.val < H + 1 := y.isLt
    if hy : 0 < y.val then
      .down ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val - 1, by omega⟩
    else if hx : 0 < x.val then
      .left ⟨x.val - 1, by have := x.isLt; omega⟩ y
    else
      .up ⟨0, Nat.zero_lt_succ W⟩ ⟨0, hH⟩
  | .down x y =>
    have hxLt : x.val < W + 1 := x.isLt
    if hx : x.val < W then
      .right ⟨x.val, hx⟩ ⟨y.val, by have := y.isLt; omega⟩
    else if hy : 0 < y.val then
      .down x ⟨y.val - 1, by omega⟩
    else
      .left ⟨W - 1, by omega⟩ ⟨0, Nat.zero_lt_succ H⟩

def GridDart.faceInvFun (W H : Nat) (hW : 0 < W) (hH : 0 < H) : GridDart W H → GridDart W H
  | .right x y =>
    have hyLt : y.val < H + 1 := y.isLt
    if hy : y.val < H then
      .down ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, hy⟩
    else if hx : 0 < x.val then
      .right ⟨x.val - 1, by have := x.isLt; omega⟩ y
    else
      .up ⟨0, Nat.zero_lt_succ W⟩ ⟨H - 1, by omega⟩
  | .up x y =>
    have hxLt : x.val < W + 1 := x.isLt
    if hx : 0 < x.val then
      .right ⟨x.val - 1, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩
    else if hy : 0 < y.val then
      .up x ⟨y.val - 1, by omega⟩
    else
      .left ⟨0, hW⟩ ⟨0, Nat.zero_lt_succ H⟩
  | .left x y =>
    have hyLt : y.val < H + 1 := y.isLt
    if hy : 0 < y.val then
      .up ⟨x.val + 1, by have := x.isLt; omega⟩ ⟨y.val - 1, by omega⟩
    else if hx : x.val + 1 < W then
      .left ⟨x.val + 1, hx⟩ y
    else
      .down ⟨W, Nat.lt_succ_self W⟩ ⟨0, hH⟩
  | .down x y =>
    have hxLt : x.val < W + 1 := x.isLt
    if hx : x.val < W then
      .left ⟨x.val, hx⟩ ⟨y.val + 1, by have := y.isLt; omega⟩
    else if hy : y.val + 1 < H then
      .down x ⟨y.val + 1, hy⟩
    else
      .right ⟨W - 1, by omega⟩ ⟨H, Nat.lt_succ_self H⟩

theorem GridDart.face_left_inv_right (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x : Fin W) (y : Fin (H + 1)) :
    GridDart.faceInvFun W H hW hH (GridDart.faceFun W H hW hH (.right x y)) = .right x y := by
  have hxLt := x.isLt; have hyLt := y.isLt
  dsimp only [GridDart.faceFun]
  by_cases hy : y.val < H
  · rw [dif_pos' hy]; dsimp only [GridDart.faceInvFun]
    congr 1 <;> exact Fin.ext (by (try dsimp only); omega)
  · rw [dif_neg' hy]
    by_cases hx : x.val + 1 < W
    · rw [dif_pos' hx]; dsimp only [GridDart.faceInvFun]; rw [dif_neg' hy]
      try (congr 1 <;> exact Fin.ext (by (try dsimp only); omega))
    · rw [dif_neg' hx]; dsimp only [GridDart.faceInvFun]
      rw [dif_neg' (Nat.lt_irrefl W), dif_neg' (by omega)]
      congr 1 <;> exact Fin.ext (by (try dsimp only); omega)

theorem GridDart.face_left_inv_up (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x : Fin (W + 1)) (y : Fin H) :
    GridDart.faceInvFun W H hW hH (GridDart.faceFun W H hW hH (.up x y)) = .up x y := by
  have hxLt := x.isLt; have hyLt := y.isLt
  dsimp only [GridDart.faceFun]
  by_cases hx : 0 < x.val
  · rw [dif_pos' hx]; dsimp only [GridDart.faceInvFun]; rw [dif_pos' (Nat.zero_lt_succ y.val)]
    try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))
  · rw [dif_neg' hx]
    by_cases hy : y.val + 1 < H
    · rw [dif_pos' hy]; dsimp only [GridDart.faceInvFun]; rw [dif_neg' hx]
      try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))
    · rw [dif_neg' hy]; dsimp only [GridDart.faceInvFun]
      rw [dif_neg' (Nat.lt_irrefl H), dif_neg' (Nat.lt_irrefl 0)]
      try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))

theorem GridDart.face_left_inv_left (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x : Fin W) (y : Fin (H + 1)) :
    GridDart.faceInvFun W H hW hH (GridDart.faceFun W H hW hH (.left x y)) = .left x y := by
  have hxLt := x.isLt; have hyLt := y.isLt
  dsimp only [GridDart.faceFun]
  by_cases hy : 0 < y.val
  · rw [dif_pos' hy]; dsimp only [GridDart.faceInvFun]; rw [dif_pos' hxLt]
    try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))
  · rw [dif_neg' hy]
    by_cases hx : 0 < x.val
    · rw [dif_pos' hx]; dsimp only [GridDart.faceInvFun]
      rw [dif_neg' hy]
      split
      · try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))
      · (try dsimp only at *); omega
    · rw [dif_neg' hx]; dsimp only [GridDart.faceInvFun]
      rw [dif_neg' (Nat.lt_irrefl 0), dif_neg' (Nat.lt_irrefl 0)]
      try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))

theorem GridDart.face_left_inv_down (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x : Fin (W + 1)) (y : Fin H) :
    GridDart.faceInvFun W H hW hH (GridDart.faceFun W H hW hH (.down x y)) = .down x y := by
  have hxLt := x.isLt; have hyLt := y.isLt
  dsimp only [GridDart.faceFun]
  by_cases hx : x.val < W
  · rw [dif_pos' hx]; dsimp only [GridDart.faceInvFun]; rw [dif_pos' hyLt]
  · rw [dif_neg' hx]
    by_cases hy : 0 < y.val
    · rw [dif_pos' hy]; dsimp only [GridDart.faceInvFun]; rw [dif_neg' hx]
      split
      · try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))
      · (try dsimp only at *); omega
    · rw [dif_neg' hy]; dsimp only [GridDart.faceInvFun]
      split
      · (try dsimp only at *); omega
      · rw [dif_neg' (by omega)]
        try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))

theorem GridDart.face_left_inv (W H : Nat) (hW : 0 < W) (hH : 0 < H) (d : GridDart W H) :
    GridDart.faceInvFun W H hW hH (GridDart.faceFun W H hW hH d) = d := by
  cases d with
  | right x y => exact GridDart.face_left_inv_right W H hW hH x y
  | up x y => exact GridDart.face_left_inv_up W H hW hH x y
  | left x y => exact GridDart.face_left_inv_left W H hW hH x y
  | down x y => exact GridDart.face_left_inv_down W H hW hH x y

theorem GridDart.face_right_inv_right (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x : Fin W) (y : Fin (H + 1)) :
    GridDart.faceFun W H hW hH (GridDart.faceInvFun W H hW hH (.right x y)) = .right x y := by
  have hxLt := x.isLt; have hyLt := y.isLt
  dsimp only [GridDart.faceInvFun]
  by_cases hy : y.val < H
  · rw [dif_pos' hy]; dsimp only [GridDart.faceFun]; rw [dif_pos' hxLt]
  · rw [dif_neg' hy]
    by_cases hx : 0 < x.val
    · rw [dif_pos' hx]; dsimp only [GridDart.faceFun]; rw [dif_neg' hy]
      split
      · try (congr 1 <;> exact Fin.ext (by (try dsimp only); omega))
      · (try dsimp only at *); omega
    · rw [dif_neg' hx]; dsimp only [GridDart.faceFun]
      split
      · (try dsimp only at *); omega
      · rw [dif_neg' (by omega)]
        try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))

theorem GridDart.face_right_inv_up (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x : Fin (W + 1)) (y : Fin H) :
    GridDart.faceFun W H hW hH (GridDart.faceInvFun W H hW hH (.up x y)) = .up x y := by
  have hxLt := x.isLt; have hyLt := y.isLt
  dsimp only [GridDart.faceInvFun]
  by_cases hx : 0 < x.val
  · rw [dif_pos' hx]; dsimp only [GridDart.faceFun]; rw [dif_pos' hyLt]
    try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))
  · rw [dif_neg' hx]
    by_cases hy : 0 < y.val
    · rw [dif_pos' hy]; dsimp only [GridDart.faceFun]; rw [dif_neg' hx]
      split
      · try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))
      · (try dsimp only at *); omega
    · rw [dif_neg' hy]; dsimp only [GridDart.faceFun]
      rw [dif_neg' (Nat.lt_irrefl 0), dif_neg' (Nat.lt_irrefl 0)]
      try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))

theorem GridDart.face_right_inv_left (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x : Fin W) (y : Fin (H + 1)) :
    GridDart.faceFun W H hW hH (GridDart.faceInvFun W H hW hH (.left x y)) = .left x y := by
  have hxLt := x.isLt; have hyLt := y.isLt
  dsimp only [GridDart.faceInvFun]
  by_cases hy : 0 < y.val
  · rw [dif_pos' hy]; dsimp only [GridDart.faceFun]; rw [dif_pos' (Nat.zero_lt_succ x.val)]
    try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))
  · rw [dif_neg' hy]
    by_cases hx : x.val + 1 < W
    · rw [dif_pos' hx]; dsimp only [GridDart.faceFun]; rw [dif_neg' hy]
      try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))
    · rw [dif_neg' hx]; dsimp only [GridDart.faceFun]
      rw [dif_neg' (Nat.lt_irrefl W), dif_neg' (Nat.lt_irrefl 0)]
      try (congr 1 <;> exact Fin.ext (by (try dsimp only); try omega))

theorem GridDart.face_right_inv_down (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x : Fin (W + 1)) (y : Fin H) :
    GridDart.faceFun W H hW hH (GridDart.faceInvFun W H hW hH (.down x y)) = .down x y := by
  have hxLt := x.isLt; have hyLt := y.isLt
  dsimp only [GridDart.faceInvFun]
  by_cases hx : x.val < W
  · rw [dif_pos' hx]; dsimp only [GridDart.faceFun]
    congr 1 <;> exact Fin.ext (by (try dsimp only); omega)
  · rw [dif_neg' hx]
    by_cases hy : y.val + 1 < H
    · rw [dif_pos' hy]; dsimp only [GridDart.faceFun]; rw [dif_neg' hx]
      congr 1 <;> exact Fin.ext (by (try dsimp only); omega)
    · rw [dif_neg' hy]; dsimp only [GridDart.faceFun]
      rw [dif_neg' (Nat.lt_irrefl H)]
      split
      · (try dsimp only at *); omega
      · try (congr 1 <;> exact Fin.ext (by (try dsimp only); omega))

theorem GridDart.face_right_inv (W H : Nat) (hW : 0 < W) (hH : 0 < H) (d : GridDart W H) :
    GridDart.faceFun W H hW hH (GridDart.faceInvFun W H hW hH d) = d := by
  cases d with
  | right x y => exact GridDart.face_right_inv_right W H hW hH x y
  | up x y => exact GridDart.face_right_inv_up W H hW hH x y
  | left x y => exact GridDart.face_right_inv_left W H hW hH x y
  | down x y => exact GridDart.face_right_inv_down W H hW hH x y

abbrev gridHypermap (W H : Nat) (hW : 0 < W) (hH : 0 < H) : _root_.Hypermap where
  Dart := GridDart W H
  edge := {
    f := GridDart.edgeFun
    inv := GridDart.edgeFun
    left_inv := GridDart.edgeFun_invol
    right_inv := GridDart.edgeFun_invol
  }
  face := {
    f := GridDart.faceFun W H hW hH
    inv := GridDart.faceInvFun W H hW hH
    left_inv := GridDart.face_left_inv W H hW hH
    right_inv := GridDart.face_right_inv W H hW hH
  }
  node := {
    f := fun d => GridDart.edgeFun (GridDart.faceInvFun W H hW hH d)
    inv := fun d => GridDart.faceFun W H hW hH (GridDart.edgeFun d)
    left_inv := fun d => by rw [GridDart.edgeFun_invol, GridDart.face_right_inv W H hW hH d]
    right_inv := fun d => by rw [GridDart.face_left_inv W H hW hH _, GridDart.edgeFun_invol]
  }
  edge_involution := GridDart.edgeFun_invol
  edge_node_face_id := fun d => by
    change GridDart.edgeFun (GridDart.edgeFun (GridDart.faceInvFun W H hW hH (GridDart.faceFun W H hW hH d))) = d
    rw [GridDart.edgeFun_invol, GridDart.face_left_inv W H hW hH d]

def GridDart.tailOf (W H : Nat) : GridDart W H → Fin (W + 1) × Fin (H + 1)
  | .right x y => (⟨x.val, by have := x.isLt; omega⟩, y)
  | .up x y    => (x, ⟨y.val, by have := y.isLt; omega⟩)
  | .left x y  => (⟨x.val + 1, by have := x.isLt; omega⟩, y)
  | .down x y  => (x, ⟨y.val + 1, by have := y.isLt; omega⟩)

def GridDart.headOf (W H : Nat) (d : GridDart W H) : Fin (W + 1) × Fin (H + 1) :=
  GridDart.tailOf W H d.edgeFun

theorem GridDart.tailOf_faceFun (W H : Nat) (hW : 0 < W) (hH : 0 < H) (d : GridDart W H) :
    GridDart.tailOf W H (GridDart.faceFun W H hW hH d) = GridDart.headOf W H d := by
  cases d with
  | right x y =>
    have hxLt := x.isLt; have hyLt := y.isLt
    dsimp only [GridDart.faceFun, GridDart.headOf, GridDart.edgeFun]
    by_cases hy : y.val < H
    · rw [dif_pos' hy]; dsimp only [GridDart.tailOf]
    · rw [dif_neg' hy]
      by_cases hx : x.val + 1 < W
      · rw [dif_pos' hx]; dsimp only [GridDart.tailOf]
      · rw [dif_neg' hx]; dsimp only [GridDart.tailOf]
        exact Prod.ext (Fin.ext (by (try dsimp only); omega)) (Fin.ext (by (try dsimp only); omega))
  | up x y =>
    have hxLt := x.isLt; have hyLt := y.isLt
    dsimp only [GridDart.faceFun, GridDart.headOf, GridDart.edgeFun]
    by_cases hx : 0 < x.val
    · rw [dif_pos' hx]; dsimp only [GridDart.tailOf]
      exact Prod.ext (Fin.ext (by (try dsimp only); omega)) (Fin.ext rfl)
    · rw [dif_neg' hx]
      by_cases hy : y.val + 1 < H
      · rw [dif_pos' hy]; dsimp only [GridDart.tailOf]
      · rw [dif_neg' hy]; dsimp only [GridDart.tailOf]
        exact Prod.ext (Fin.ext (by (try dsimp only); omega)) (Fin.ext (by (try dsimp only); omega))
  | left x y =>
    have hxLt := x.isLt; have hyLt := y.isLt
    dsimp only [GridDart.faceFun, GridDart.headOf, GridDart.edgeFun]
    by_cases hy : 0 < y.val
    · rw [dif_pos' hy]; dsimp only [GridDart.tailOf]
      exact Prod.ext (Fin.ext rfl) (Fin.ext (by (try dsimp only); omega))
    · rw [dif_neg' hy]
      by_cases hx : 0 < x.val
      · rw [dif_pos' hx]; dsimp only [GridDart.tailOf]
        exact Prod.ext (Fin.ext (by (try dsimp only); omega)) (Fin.ext rfl)
      · rw [dif_neg' hx]; dsimp only [GridDart.tailOf]
        exact Prod.ext (Fin.ext (by (try dsimp only); omega)) (Fin.ext (by (try dsimp only); omega))
  | down x y =>
    have hxLt := x.isLt; have hyLt := y.isLt
    dsimp only [GridDart.faceFun, GridDart.headOf, GridDart.edgeFun]
    by_cases hx : x.val < W
    · rw [dif_pos' hx]; dsimp only [GridDart.tailOf]
    · rw [dif_neg' hx]
      by_cases hy : 0 < y.val
      · rw [dif_pos' hy]; dsimp only [GridDart.tailOf]
        exact Prod.ext (Fin.ext rfl) (Fin.ext (by (try dsimp only); omega))
      · rw [dif_neg' hy]; dsimp only [GridDart.tailOf]
        exact Prod.ext (Fin.ext (by (try dsimp only); omega)) (Fin.ext (by (try dsimp only); omega))

theorem GridDart.tailOf_node (W H : Nat) (hW : 0 < W) (hH : 0 < H) (d : GridDart W H) :
    GridDart.tailOf W H ((gridHypermap W H hW hH).node.f d) = GridDart.tailOf W H d := by
  let H0 := gridHypermap W H hW hH
  let w := H0.face.inv d
  have hdw : d = H0.face.f w := (H0.face.right_inv d).symm
  calc GridDart.tailOf W H (H0.node.f d)
      = GridDart.tailOf W H (H0.node.f (H0.face.f w)) := by rw [← hdw]
    _ = GridDart.tailOf W H (H0.edge.f w) := by rw [node_face_eq_edge H0 w]
    _ = GridDart.headOf W H w := rfl
    _ = GridDart.tailOf W H (GridDart.faceFun W H hW hH w) := (GridDart.tailOf_faceFun W H hW hH w).symm
    _ = GridDart.tailOf W H (H0.face.f w) := rfl
    _ = GridDart.tailOf W H d := by rw [← hdw]

theorem GridDart.tailOf_sameOrbit_node (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x y : (gridHypermap W H hW hH).Dart) (h : SameOrbit (gridHypermap W H hW hH).node x y) :
    GridDart.tailOf W H x = GridDart.tailOf W H y := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => rfl
  | succ m ih => rw [perm_iter_succ_left, GridDart.tailOf_node, ih]

def GridDart.faceOf (W H : Nat) : GridDart W H → Option (Fin W × Fin H)
  | .right x y => if hy : y.val < H then some (x, ⟨y.val, hy⟩) else none
  | .up x y    => if hx : 0 < x.val then some (⟨x.val - 1, by have := x.isLt; omega⟩, y) else none
  | .left x y  => if hy : 0 < y.val then some (x, ⟨y.val - 1, by have := y.isLt; omega⟩) else none
  | .down x y  => if hx : x.val < W then some (⟨x.val, hx⟩, y) else none

theorem GridDart.faceOf_faceFun (W H : Nat) (hW : 0 < W) (hH : 0 < H) (d : GridDart W H) :
    GridDart.faceOf W H (GridDart.faceFun W H hW hH d) = GridDart.faceOf W H d := by
  cases d with
  | right x y =>
    have hxLt := x.isLt; have hyLt := y.isLt
    dsimp only [GridDart.faceFun, GridDart.faceOf]
    by_cases hy : y.val < H
    · rw [dif_pos' hy]; dsimp only [GridDart.faceOf]
      rw [dif_pos' hy]
      exact congrArg some (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl))
    · rw [dif_neg' hy, dif_neg' hy]
      by_cases hx : x.val + 1 < W
      · rw [dif_pos' hx]; dsimp only [GridDart.faceOf]; rw [dif_neg' hy]
      · rw [dif_neg' hx]; dsimp only [GridDart.faceOf]; rw [dif_neg' (Nat.lt_irrefl W)]
  | up x y =>
    have hxLt := x.isLt; have hyLt := y.isLt
    dsimp only [GridDart.faceFun, GridDart.faceOf]
    by_cases hx : 0 < x.val
    · rw [dif_pos' hx]; dsimp only [GridDart.faceOf]
      rw [dif_pos' hx]
      exact congrArg some (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega)))
    · rw [dif_neg' hx, dif_neg' hx]
      by_cases hy : y.val + 1 < H
      · rw [dif_pos' hy]; dsimp only [GridDart.faceOf]; rw [dif_neg' hx]
      · rw [dif_neg' hy]; dsimp only [GridDart.faceOf]; rw [dif_neg' (Nat.lt_irrefl H)]
  | left x y =>
    have hxLt := x.isLt; have hyLt := y.isLt
    dsimp only [GridDart.faceFun, GridDart.faceOf]
    by_cases hy : 0 < y.val
    · rw [dif_pos' hy]; dsimp only [GridDart.faceOf]; rw [dif_pos' hxLt, dif_pos' hy]
    · rw [dif_neg' hy, dif_neg' hy]
      by_cases hx : 0 < x.val
      · rw [dif_pos' hx]; dsimp only [GridDart.faceOf]; rw [dif_neg' hy]
      · rw [dif_neg' hx]; dsimp only [GridDart.faceOf]; rw [dif_neg' (Nat.lt_irrefl 0)]
  | down x y =>
    have hxLt := x.isLt; have hyLt := y.isLt
    dsimp only [GridDart.faceFun, GridDart.faceOf]
    by_cases hx : x.val < W
    · rw [dif_pos' hx]; dsimp only [GridDart.faceOf]; rw [dif_pos' hyLt, dif_pos' hx]
    · rw [dif_neg' hx, dif_neg' hx]
      by_cases hy : 0 < y.val
      · rw [dif_pos' hy]; dsimp only [GridDart.faceOf]; rw [dif_neg' hx]
      · rw [dif_neg' hy]; dsimp only [GridDart.faceOf]; rw [dif_neg' (Nat.lt_irrefl 0)]

theorem GridDart.faceOf_sameOrbit_face (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x y : (gridHypermap W H hW hH).Dart) (h : SameOrbit (gridHypermap W H hW hH).face x y) :
    GridDart.faceOf W H x = GridDart.faceOf W H y := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => rfl
  | succ m ih => rw [perm_iter_succ_left]; dsimp [gridHypermap]; rw [GridDart.faceOf_faceFun, ih]

def gridDarts (W H : Nat) : List (GridDart W H) :=
  (listFinPair W (H + 1)).map (fun p => .right p.1 p.2) ++
  (listFinPair (W + 1) H).map (fun p => .up p.1 p.2) ++
  (listFinPair W (H + 1)).map (fun p => .left p.1 p.2) ++
  (listFinPair (W + 1) H).map (fun p => .down p.1 p.2)

theorem gridDarts_nodup (W H : Nat) : (gridDarts W H).Nodup := by
  dsimp [gridDarts]
  refine pairwise_ne_append (pairwise_ne_append (pairwise_ne_append ?_ ?_ ?_) ?_ ?_) ?_ ?_
  · exact pairwise_ne_map (fun a b h => by injection h with h1 h2; exact Prod.ext h1 h2)
      (nodup_listFinPair W (H + 1))
  · exact pairwise_ne_map (fun a b h => by injection h with h1 h2; exact Prod.ext h1 h2)
      (nodup_listFinPair (W + 1) H)
  · intro x hx y hy hxy
    rw [List.mem_map] at hx hy; rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; cases hxy
  · exact pairwise_ne_map (fun a b h => by injection h with h1 h2; exact Prod.ext h1 h2)
      (nodup_listFinPair W (H + 1))
  · intro x hx y hy hxy
    simp only [List.mem_append, List.mem_map] at hx hy
    rcases hy with ⟨_, _, rfl⟩
    rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hxy
  · exact pairwise_ne_map (fun a b h => by injection h with h1 h2; exact Prod.ext h1 h2)
      (nodup_listFinPair (W + 1) H)
  · intro x hx y hy hxy
    simp only [List.mem_append, List.mem_map] at hx hy
    rcases hy with ⟨_, _, rfl⟩
    rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hxy

theorem gridDarts_complete (W H : Nat) (d : GridDart W H) : d ∈ gridDarts W H := by
  cases d with
  | right x y =>
    simp only [gridDarts, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨(x, y), mem_listFinPair _, rfl⟩))
  | up x y =>
    simp only [gridDarts, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨(x, y), mem_listFinPair _, rfl⟩))
  | left x y =>
    simp only [gridDarts, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨(x, y), mem_listFinPair _, rfl⟩)
  | down x y =>
    simp only [gridDarts, List.mem_append, List.mem_map]
    exact Or.inr ⟨(x, y), mem_listFinPair _, rfl⟩

theorem gridDarts_ne_nil (W H : Nat) (hW : 0 < W) : gridDarts W H ≠ [] := by
  intro h
  have := gridDarts_complete W H (GridDart.right ⟨0, hW⟩ ⟨0, Nat.zero_lt_succ H⟩)
  rw [h] at this; cases this

theorem gridDarts_length (W H : Nat) :
    (gridDarts W H).length = 4 * (W * H) + 2 * W + 2 * H := by
  dsimp [gridDarts]
  simp only [List.length_append, List.length_map, length_listFinPair, Nat.mul_add, Nat.add_mul]
  omega

theorem gridHypermap_node_right (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x : Fin W) (y : Fin (H + 1)) (hy : y.val < H) :
    (gridHypermap W H hW hH).node.f (GridDart.right x y) =
      GridDart.up ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, hy⟩ := by
  dsimp [gridHypermap, GridDart.faceInvFun]; rw [dif_pos' hy]; rfl

theorem gridHypermap_node_left_bot (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x : Fin W) (hx : x.val + 1 < W) :
    (gridHypermap W H hW hH).node.f (GridDart.left x ⟨0, Nat.zero_lt_succ H⟩) =
      GridDart.right ⟨x.val + 1, hx⟩ ⟨0, Nat.zero_lt_succ H⟩ := by
  dsimp [gridHypermap, GridDart.faceInvFun]
  rw [dif_pos' hx]; rfl

theorem gridHypermap_node_left_bot_last (W H : Nat) (hW : 0 < W) (hH : 0 < H) :
    (gridHypermap W H hW hH).node.f (GridDart.left ⟨W - 1, by omega⟩ ⟨0, Nat.zero_lt_succ H⟩) =
      GridDart.up ⟨W, Nat.lt_succ_self W⟩ ⟨0, hH⟩ := by
  dsimp [gridHypermap, GridDart.faceInvFun]
  rw [dif_neg' (by omega)]; rfl

theorem gridHypermap_node_down_lt (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x : Fin (W + 1)) (y : Fin H) (hx : x.val < W) :
    (gridHypermap W H hW hH).node.f (GridDart.down x y) =
      GridDart.right ⟨x.val, hx⟩ ⟨y.val + 1, by have := y.isLt; omega⟩ := by
  dsimp [gridHypermap, GridDart.faceInvFun]; rw [dif_pos' hx]; rfl

theorem gridHypermap_node_down_wall (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (y : Fin H) (hy : y.val + 1 < H) :
    (gridHypermap W H hW hH).node.f (GridDart.down ⟨W, Nat.lt_succ_self W⟩ y) =
      GridDart.up ⟨W, Nat.lt_succ_self W⟩ ⟨y.val + 1, hy⟩ := by
  dsimp [gridHypermap, GridDart.faceInvFun]
  rw [dif_neg' (Nat.lt_irrefl W), dif_pos' hy]; rfl

theorem gridHypermap_reachEN_all (W H : Nat) (hW : 0 < W) (hH : 0 < H) (d : GridDart W H) :
    ReachEN (gridHypermap W H hW hH).edge (gridHypermap W H hW hH).node
      (GridDart.right ⟨0, hW⟩ ⟨0, Nat.zero_lt_succ H⟩) d := by
  let H0 := gridHypermap W H hW hH
  let base : GridDart W H := GridDart.right ⟨0, hW⟩ ⟨0, Nat.zero_lt_succ H⟩
  have step_e : ∀ u : GridDart W H, ReachEN H0.edge H0.node u (H0.edge.f u) := fun u =>
    ⟨WalkEN.step (StepEN.e_fwd u) (WalkEN.refl _)⟩
  have step_n : ∀ u : GridDart W H, ReachEN H0.edge H0.node u (H0.node.f u) := fun u =>
    ⟨WalkEN.step (StepEN.n_fwd u) (WalkEN.refl _)⟩
  have reach_right_bot : ∀ (k : Nat) (hk : k < W),
      ReachEN H0.edge H0.node base (GridDart.right ⟨k, hk⟩ ⟨0, Nat.zero_lt_succ H⟩) := by
    intro k
    induction k with
    | zero => intro _; exact reachEN_refl _ _ _
    | succ m ih =>
      intro hm
      have hm0 : m < W := Nat.lt_trans (Nat.lt_succ_self m) hm
      have h1 := ih hm0
      have h2 := step_e (GridDart.right ⟨m, hm0⟩ ⟨0, Nat.zero_lt_succ H⟩)
      have h3 := step_n (GridDart.left ⟨m, hm0⟩ ⟨0, Nat.zero_lt_succ H⟩)
      rw [gridHypermap_node_left_bot W H hW hH ⟨m, hm0⟩ hm] at h3
      exact reachEN_trans _ _ h1 (reachEN_trans _ _ h2 h3)
  have reach_up_bot : ∀ vx : Fin (W + 1),
      ReachEN H0.edge H0.node base (GridDart.up vx ⟨0, hH⟩) := by
    intro vx
    have hxLt := vx.isLt
    by_cases hx : vx.val < W
    · have h1 := reach_right_bot vx.val hx
      have h2 := step_n (GridDart.right ⟨vx.val, hx⟩ ⟨0, Nat.zero_lt_succ H⟩)
      rw [gridHypermap_node_right W H hW hH ⟨vx.val, hx⟩ ⟨0, Nat.zero_lt_succ H⟩ hH] at h2
      have hvx : (⟨vx.val, Nat.lt_trans hx (Nat.lt_succ_self W)⟩ : Fin (W + 1)) = vx := Fin.ext rfl
      rw [hvx] at h2
      exact reachEN_trans _ _ h1 h2
    · have h1 := reach_right_bot (W - 1) (by omega)
      have h2 := step_e (GridDart.right ⟨W - 1, by omega⟩ ⟨0, Nat.zero_lt_succ H⟩)
      have h3 := step_n (GridDart.left ⟨W - 1, by omega⟩ ⟨0, Nat.zero_lt_succ H⟩)
      rw [gridHypermap_node_left_bot_last W H hW hH] at h3
      have hvx : (⟨W, Nat.lt_succ_self W⟩ : Fin (W + 1)) = vx := Fin.ext (by dsimp only; omega)
      rw [hvx] at h3
      exact reachEN_trans _ _ h1 (reachEN_trans _ _ h2 h3)
  have reach_up : ∀ (y : Nat) (hy : y < H) (vx : Fin (W + 1)),
      ReachEN H0.edge H0.node base (GridDart.up vx ⟨y, hy⟩) := by
    intro y
    induction y with
    | zero => intro _ vx; exact reach_up_bot vx
    | succ m ih =>
      intro hm vx
      have hxLt := vx.isLt
      have hm0 : m < H := Nat.lt_trans (Nat.lt_succ_self m) hm
      have h1 := ih hm0 vx
      have h2 := step_e (GridDart.up vx ⟨m, hm0⟩)
      by_cases hx : vx.val < W
      · have h3 := step_n (GridDart.down vx ⟨m, hm0⟩)
        rw [gridHypermap_node_down_lt W H hW hH vx ⟨m, hm0⟩ hx] at h3
        let yNext : Fin (H + 1) := ⟨m + 1, Nat.lt_trans hm (Nat.lt_succ_self H)⟩
        have h4 := step_n (GridDart.right ⟨vx.val, hx⟩ yNext)
        rw [gridHypermap_node_right W H hW hH ⟨vx.val, hx⟩ yNext hm] at h4
        have hvx : (⟨vx.val, Nat.lt_trans hx (Nat.lt_succ_self W)⟩ : Fin (W + 1)) = vx := Fin.ext rfl
        rw [hvx] at h4
        exact reachEN_trans _ _ (reachEN_trans _ _ h1 h2) (reachEN_trans _ _ h3 h4)
      · have hvx : vx = ⟨W, Nat.lt_succ_self W⟩ := Fin.ext (by dsimp only; omega)
        subst hvx
        have h3 := step_n (GridDart.down ⟨W, Nat.lt_succ_self W⟩ ⟨m, hm0⟩)
        rw [gridHypermap_node_down_wall W H hW hH ⟨m, hm0⟩ hm] at h3
        exact reachEN_trans _ _ (reachEN_trans _ _ h1 h2) h3
  have reach_right : ∀ x y, ReachEN H0.edge H0.node base (GridDart.right x y) := by
    intro x y
    have hyLt := y.isLt
    cases hy0 : y.val with
    | zero =>
      have hyfin : y = ⟨0, Nat.zero_lt_succ H⟩ := Fin.ext hy0
      rw [hyfin]; exact reach_right_bot x.val x.isLt
    | succ y' =>
      have h1 := reach_up y' (by omega) ⟨x.val, by have := x.isLt; omega⟩
      have h2 := step_e (GridDart.up ⟨x.val, by have := x.isLt; omega⟩ ⟨y', by omega⟩)
      have h3 := step_n (GridDart.down ⟨x.val, by have := x.isLt; omega⟩ ⟨y', by omega⟩)
      rw [gridHypermap_node_down_lt W H hW hH _ _ x.isLt] at h3
      have hyfin : (⟨y' + 1, by omega⟩ : Fin (H + 1)) = y := Fin.ext hy0.symm
      rw [hyfin] at h3
      exact reachEN_trans _ _ h1 (reachEN_trans _ _ h2 h3)
  cases d with
  | right x y => exact reach_right x y
  | left x y => exact reachEN_trans _ _ (reach_right x y) (step_e (GridDart.right x y))
  | up x y => exact reach_up y.val y.isLt x
  | down x y => exact reachEN_trans _ _ (reach_up y.val y.isLt x) (step_e (GridDart.up x y))

theorem gridHypermap_isPlanar (W H : Nat) (hW : 0 < W) (hH : 0 < H) :
    Math.IsPlanar (gridHypermap W H hW hH) (gridDarts W H) := by
  classical
  let H0 := gridHypermap W H hW hH
  let darts := gridDarts W H
  have hnd : darts.Nodup := gridDarts_nodup W H
  have hall : ∀ d : H0.Dart, d ∈ darts := gridDarts_complete W H
  have hne : darts ≠ [] := gridDarts_ne_nil W H hW
  refine (eulerChar_le_two_mul_numComponents H0 darts hnd hall (Nat.le_refl _)).2.mpr ⟨?_, ?_⟩
  · have hge0 : 0 ≤ genusDeficit H0.hypermapToTriple darts.length darts :=
      genusDeficit_nonneg H0.hypermapToTriple darts hnd hall (Nat.le_refl _)
    have hC : countRelClasses (ReachEN H0.edge H0.node) darts = 1 :=
      countRelClasses_eq_one_of_forall (ReachEN H0.edge H0.node)
        (GridDart.right ⟨0, hW⟩ ⟨0, Nat.zero_lt_succ H⟩)
        (fun x _ => gridHypermap_reachEN_all W H hW hH x) hne
        (fun h => reachEN_symm H0.edge H0.node h)
        (fun h1 h2 => reachEN_trans H0.edge H0.node h1 h2)
    have hE2 : darts.length ≤ 2 * countOrbits H0.edge darts.length darts :=
      (length_le_two_mul_countOrbits_of_involution H0.edge H0.edge_involution darts hnd hall (Nat.le_refl _)).1
    have hV_eq : countOrbits H0.node darts.length darts = countRelClasses (SameOrbit H0.node) darts :=
      countOrbits_eq_countRelClasses H0.node darts hall (Nat.le_refl _) darts
    have hF_eq : countOrbits H0.face darts.length darts = countRelClasses (SameOrbit H0.face) darts :=
      countOrbits_eq_countRelClasses H0.face darts hall (Nat.le_refl _) darts
    have hV_ge : (W + 1) * (H + 1) ≤ countRelClasses (SameOrbit H0.node) darts := by
      have hlen : (listFinPair (W + 1) (H + 1)).length = (W + 1) * (H + 1) :=
        length_listFinPair (W + 1) (H + 1)
      rw [← hlen]
      refine countRelClasses_ge_of_surj (SameOrbit H0.node)
        (sameOrbit_refl H0.node)
        (fun h => sameOrbit_symm_of_complete H0.node darts hall h)
        (fun h1 h2 => sameOrbit_trans H0.node h1 h2)
        (GridDart.tailOf W H) (GridDart.tailOf_sameOrbit_node W H hW hH)
        darts (listFinPair (W + 1) (H + 1)) (nodup_listFinPair (W + 1) (H + 1)) ?_
      rintro ⟨vx, vy⟩ _
      by_cases hx : vx.val < W
      · refine ⟨GridDart.right ⟨vx.val, hx⟩ vy, hall _, ?_⟩
        dsimp [GridDart.tailOf]
      · refine ⟨GridDart.left ⟨W - 1, by omega⟩ vy, hall _, ?_⟩
        dsimp [GridDart.tailOf]
        have hvx : vx.val = W := by have := vx.isLt; omega
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)
    have hF_ge : W * H + 1 ≤ countRelClasses (SameOrbit H0.face) darts := by
      let allF : List (Option (Fin W × Fin H)) := none :: (listFinPair W H).map some
      have hF_nd : allF.Nodup := by
        refine List.Pairwise.cons ?_ (pairwise_ne_map (fun a b h => by injection h) (nodup_listFinPair W H))
        intro x hx h
        rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; cases h
      have hF_len : allF.length = W * H + 1 := by
        dsimp [allF]; rw [List.length_map, length_listFinPair]
      rw [← hF_len]
      refine countRelClasses_ge_of_surj (SameOrbit H0.face)
        (sameOrbit_refl H0.face)
        (fun h => sameOrbit_symm_of_complete H0.face darts hall h)
        (fun h1 h2 => sameOrbit_trans H0.face h1 h2)
        (GridDart.faceOf W H) (GridDart.faceOf_sameOrbit_face W H hW hH)
        darts allF hF_nd ?_
      intro f hf
      cases f with
      | none =>
        refine ⟨GridDart.left ⟨0, hW⟩ ⟨0, Nat.zero_lt_succ H⟩, hall _, ?_⟩
        dsimp [GridDart.faceOf]
      | some p =>
        refine ⟨GridDart.right p.1 ⟨p.2.val, by have := p.2.isLt; omega⟩, hall _, ?_⟩
        dsimp only [GridDart.faceOf]; split <;> (try rfl); (try dsimp only at *); omega
    have hD_len : darts.length = 4 * (W * H) + 2 * W + 2 * H := gridDarts_length W H
    have hV_nat : W * H + W + H + 1 ≤ countOrbits H0.node darts.length darts := by
      rw [hV_eq]; have : (W + 1) * (H + 1) = W * H + W + H + 1 := by simp only [Nat.mul_add, Nat.add_mul]; omega
      omega
    have hE_nat : 2 * (W * H) + W + H ≤ countOrbits H0.edge darts.length darts := by omega
    have hF_nat : W * H + 1 ≤ countOrbits H0.face darts.length darts := by rw [hF_eq]; exact hF_ge
    dsimp only [genusDeficit, hypermapToTriple] at hge0 ⊢
    rw [hC] at hge0 ⊢
    omega
  · exact GridDart.edgeFun_ne

theorem exists_pixelAdj_dart {W H : Nat} (p q : Fin W × Fin H) (hpq : PixelAdj p q) :
    ∃ d : GridDart W H,
      GridDart.faceOf W H d = some p ∧ GridDart.faceOf W H d.edgeFun = some q := by
  have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hq1 := q.1.isLt; have hq2 := q.2.isLt
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨.up ⟨q.1.val, Nat.lt_trans hq1 (Nat.lt_succ_self W)⟩ p.2, ?_, ?_⟩
    · dsimp only [GridDart.faceOf]; split
      · congr 1; exact Prod.ext (Fin.ext (by (try dsimp only); omega)) rfl
      · (try dsimp only at *); omega
    · dsimp only [GridDart.edgeFun, GridDart.faceOf]; split
      · congr 1; exact Prod.ext (Fin.ext rfl) h2
      · (try dsimp only at *); omega
  · refine ⟨.down ⟨p.1.val, Nat.lt_trans hp1 (Nat.lt_succ_self W)⟩ p.2, ?_, ?_⟩
    · dsimp only [GridDart.faceOf]; rw [dif_pos' hp1]
    · dsimp only [GridDart.edgeFun, GridDart.faceOf]; split
      · congr 1; exact Prod.ext (Fin.ext (by (try dsimp only); omega)) h2
      · (try dsimp only at *); omega
  · refine ⟨.left p.1 ⟨q.2.val, Nat.lt_trans hq2 (Nat.lt_succ_self H)⟩, ?_, ?_⟩
    · dsimp only [GridDart.faceOf]; split
      · congr 1; exact Prod.ext rfl (Fin.ext (by (try dsimp only); omega))
      · (try dsimp only at *); omega
    · dsimp only [GridDart.edgeFun, GridDart.faceOf]; split
      · congr 1; exact Prod.ext h1 (Fin.ext rfl)
      · (try dsimp only at *); omega
  · refine ⟨.right p.1 ⟨p.2.val, Nat.lt_trans hp2 (Nat.lt_succ_self H)⟩, ?_, ?_⟩
    · dsimp only [GridDart.faceOf]; rw [dif_pos' hp2]
    · dsimp only [GridDart.edgeFun, GridDart.faceOf]; split
      · congr 1; exact Prod.ext h1 (Fin.ext (by (try dsimp only); omega))
      · (try dsimp only at *); omega

/-! ## 4. Part C: Greedy Matte Contraction and `four_color_real_plane_finite` -/

def findRegion {k W H : Nat} (matte : Fin k → Fin W × Fin H → Bool) (p : Fin W × Fin H) :
    List (Fin k) → Option (Fin k)
  | [] => none
  | r :: rs => if matte r p then some r else findRegion matte p rs

theorem findRegion_some_prop {k W H : Nat} (matte : Fin k → Fin W × Fin H → Bool) (p : Fin W × Fin H) :
    ∀ (L : List (Fin k)) {r : Fin k}, findRegion matte p L = some r → matte r p = true
  | [], _, h => by cases h
  | x :: xs, r, h => by
    dsimp only [findRegion] at h
    by_cases hx : matte x p = true
    · rw [if_pos' hx] at h; injection h with hxr; subst hxr; exact hx
    · rw [if_neg' hx] at h; exact findRegion_some_prop matte p xs h

theorem findRegion_eq_some_of_mem {k W H : Nat} (matte : Fin k → Fin W × Fin H → Bool)
    (hdisj : ∀ r s : Fin k, r ≠ s → ∀ q, ¬ (matte r q = true ∧ matte s q = true))
    (p : Fin W × Fin H) :
    ∀ (L : List (Fin k)) {r : Fin k}, r ∈ L → matte r p = true → findRegion matte p L = some r
  | [], _, hr, _ => by cases hr
  | x :: xs, r, hr, hm => by
    dsimp only [findRegion]
    by_cases hx : matte x p = true
    · rw [if_pos' hx]
      by_cases heq : x = r
      · subst heq; rfl
      · exfalso; exact hdisj x r heq p ⟨hx, hm⟩
    · rw [if_neg' hx]
      cases hr with
      | head _ => exact absurd hm hx
      | tail _ hrs => exact findRegion_eq_some_of_mem matte hdisj p xs hrs hm

def dartRegion {m : Spec.Map} (D : FinitePixelMap m) (d : GridDart D.W D.H) : Option (Fin D.k) :=
  match GridDart.faceOf D.W D.H d with
  | none => none
  | some p => findRegion D.matte p (listFin D.k)

theorem dartRegion_eq_some_of_matte {m : Spec.Map} (D : FinitePixelMap m)
    {d : GridDart D.W D.H} {p : Fin D.W × Fin D.H} {r : Fin D.k}
    (hf : GridDart.faceOf D.W D.H d = some p) (hm : D.matte r p = true) :
    dartRegion D d = some r := by
  dsimp only [dartRegion]
  rw [hf]
  exact findRegion_eq_some_of_mem D.matte D.matte_disj p (listFin D.k) (mem_listFin r) hm

theorem dartRegion_some_imp_matte {m : Spec.Map} (D : FinitePixelMap m)
    {d : GridDart D.W D.H} {r : Fin D.k} (hd : dartRegion D d = some r) :
    ∃ p : Fin D.W × Fin D.H, GridDart.faceOf D.W D.H d = some p ∧ D.matte r p = true := by
  dsimp only [dartRegion] at hd
  cases hf : GridDart.faceOf D.W D.H d with
  | none => rw [hf] at hd; cases hd
  | some p =>
    rw [hf] at hd
    exact ⟨p, rfl, findRegion_some_prop D.matte p (listFin D.k) hd⟩

theorem exists_boundary_dart {m : Spec.Map} (D : FinitePixelMap m) (r : Fin D.k) :
    ∃ g : GridDart D.W D.H, ∃ p : Fin D.W × Fin D.H,
      GridDart.faceOf D.W D.H g = some p ∧ D.matte r p = true ∧
      dartRegion D g.edgeFun ≠ some r := by
  obtain ⟨p0, hp0⟩ := D.matte_nonempty r
  have find_rightmost : ∀ (n : Nat) (x : Nat) (hx : x < D.W),
      D.W - 1 - x ≤ n → D.matte r (⟨x, hx⟩, p0.2) = true →
      ∃ q : Fin D.W × Fin D.H, D.matte r q = true ∧
        (q.1.val + 1 = D.W ∨
         ∃ hlt : q.1.val + 1 < D.W, D.matte r (⟨q.1.val + 1, hlt⟩, q.2) = false) := by
    intro n
    induction n with
    | zero =>
      intro x hx hle hm
      have hxW : x + 1 = D.W := by have := D.W_pos; omega
      exact ⟨(⟨x, hx⟩, p0.2), hm, Or.inl hxW⟩
    | succ m ih =>
      intro x hx hle hm
      by_cases hxW : x + 1 = D.W
      · exact ⟨(⟨x, hx⟩, p0.2), hm, Or.inl hxW⟩
      · have hlt : x + 1 < D.W := by omega
        cases hnext : D.matte r (⟨x + 1, hlt⟩, p0.2) with
        | false => exact ⟨(⟨x, hx⟩, p0.2), hm, Or.inr ⟨hlt, hnext⟩⟩
        | true => exact ih (x + 1) hlt (by omega) hnext
  obtain ⟨q, hq, hbd⟩ := find_rightmost D.W p0.1.val p0.1.isLt (by omega) hp0
  rcases hbd with hW_end | ⟨hlt, hfalse⟩
  · refine ⟨GridDart.up ⟨D.W, Nat.lt_succ_self D.W⟩ q.2, q, ?_, hq, ?_⟩
    · dsimp only [GridDart.faceOf]
      rw [dif_pos' D.W_pos]
      exact congrArg some (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
    · dsimp only [dartRegion, GridDart.edgeFun, GridDart.faceOf]
      rw [dif_neg' (Nat.lt_irrefl D.W)]
      intro h; cases h
  · refine ⟨GridDart.up ⟨q.1.val + 1, Nat.lt_trans hlt (Nat.lt_succ_self D.W)⟩ q.2, q, ?_, hq, ?_⟩
    · dsimp only [GridDart.faceOf]
      rw [dif_pos' (Nat.zero_lt_succ q.1.val)]
      exact congrArg some (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
    · dsimp only [dartRegion, GridDart.edgeFun, GridDart.faceOf]
      rw [dif_pos' hlt]
      intro hdr
      have hm_true := findRegion_some_prop D.matte (⟨q.1.val + 1, hlt⟩, q.2) (listFin D.k) hdr
      rw [hm_true] at hfalse; cases hfalse

theorem gridHypermap_sameFace_of_faceOf (W H : Nat) (hW : 0 < W) (hH : 0 < H)
    (x y : GridDart W H) (p : Fin W × Fin H)
    (hx : GridDart.faceOf W H x = some p) (hy : GridDart.faceOf W H y = some p) :
    SameOrbit (gridHypermap W H hW hH).face x y := by
  let H0 := gridHypermap W H hW hH
  have hp1 := p.1.isLt; have hp2 := p.2.isLt
  let d0 : GridDart W H := GridDart.right p.1 ⟨p.2.val, Nat.lt_trans hp2 (Nat.lt_succ_self H)⟩
  let d1 : GridDart W H := GridDart.up ⟨p.1.val + 1, by omega⟩ p.2
  let d2 : GridDart W H := GridDart.left p.1 ⟨p.2.val + 1, by omega⟩
  let d3 : GridDart W H := GridDart.down ⟨p.1.val, by omega⟩ p.2
  have hf01 : H0.face.f d0 = d1 := by
    dsimp [H0, GridDart.faceFun, d0, d1]; rw [dif_pos' hp2]
  have hreach : ∀ z : GridDart W H, GridDart.faceOf W H z = some p → SameOrbit H0.face d0 z := by
    intro z hz
    have h0 : SameOrbit H0.face d0 d0 := sameOrbit_refl H0.face d0
    have h1 : SameOrbit H0.face d0 d1 := sameOrbit_step H0.face hf01
    have hf12 : H0.face.f d1 = d2 := by
      dsimp [H0, GridDart.faceFun, d1, d2]
    have h2 : SameOrbit H0.face d0 d2 := sameOrbit_trans H0.face h1 (sameOrbit_step H0.face hf12)
    have hf23 : H0.face.f d2 = d3 := by
      dsimp [H0, GridDart.faceFun, d2, d3]
    have h3 : SameOrbit H0.face d0 d3 := sameOrbit_trans H0.face h2 (sameOrbit_step H0.face hf23)
    cases z with
    | right zx zy =>
      dsimp only [GridDart.faceOf] at hz
      by_cases hzy : zy.val < H
      · rw [dif_pos' hzy] at hz
        have hpe := Option.some.inj hz
        have hz_eq : GridDart.right zx zy = d0 := by
          congr 1; exact congrArg Prod.fst hpe
          exact Fin.ext (by exact congrArg (fun a => a.2.val) hpe)
        rw [hz_eq]; exact h0
      · rw [dif_neg' hzy] at hz; cases hz
    | up zx zy =>
      dsimp only [GridDart.faceOf] at hz
      by_cases hzx : 0 < zx.val
      · rw [dif_pos' hzx] at hz
        have hpe := Option.some.inj hz
        have hz_eq : GridDart.up zx zy = d1 := by
          congr 1
          · exact Fin.ext (by have := congrArg (fun a => a.1.val) hpe; dsimp only at this ⊢; omega)
          · exact congrArg Prod.snd hpe
        rw [hz_eq]; exact h1
      · rw [dif_neg' hzx] at hz; cases hz
    | left zx zy =>
      dsimp only [GridDart.faceOf] at hz
      by_cases hzy : 0 < zy.val
      · rw [dif_pos' hzy] at hz
        have hpe := Option.some.inj hz
        have hz_eq : GridDart.left zx zy = d2 := by
          congr 1
          · exact congrArg Prod.fst hpe
          · exact Fin.ext (by have := congrArg (fun a => a.2.val) hpe; dsimp only at this ⊢; omega)
        rw [hz_eq]; exact h2
      · rw [dif_neg' hzy] at hz; cases hz
    | down zx zy =>
      dsimp only [GridDart.faceOf] at hz
      by_cases hzx : zx.val < W
      · rw [dif_pos' hzx] at hz
        have hpe := Option.some.inj hz
        have hz_eq : GridDart.down zx zy = d3 := by
          congr 1
          · exact Fin.ext (by exact congrArg (fun a => a.1.val) hpe)
          · exact congrArg Prod.snd hpe
        rw [hz_eq]; exact h3
      · rw [dif_neg' hzx] at hz; cases hz
  have hsym := sameOrbit_symm_of_complete H0.face (gridDarts W H) (gridDarts_complete W H) (hreach x hx)
  exact sameOrbit_trans H0.face hsym (hreach y hy)

inductive MergedByDel {W H : Nat} {D_Dart : Type} (toGrid : D_Dart → GridDart W H) :
    Fin W × Fin H → Fin W × Fin H → Prop
  | refl (p : Fin W × Fin H) : MergedByDel toGrid p p
  | del {p q : Fin W × Fin H} {g : GridDart W H}
      (hg1 : GridDart.faceOf W H g = some p)
      (hg2 : GridDart.faceOf W H g.edgeFun = some q)
      (hno : ¬ ∃ u : D_Dart, toGrid u = g) : MergedByDel toGrid p q
  | symm {p q : Fin W × Fin H} : MergedByDel toGrid p q → MergedByDel toGrid q p
  | trans {p q r : Fin W × Fin H} :
      MergedByDel toGrid p q → MergedByDel toGrid q r → MergedByDel toGrid p r

theorem mergedByDel_deleteEdge {W H : Nat} (Hcur : _root_.Hypermap) [DecidableEq Hcur.Dart]
    (d0 : Hcur.Dart) (toGrid : Hcur.Dart → GridDart W H)
    (hedge : ∀ u : Hcur.Dart, (toGrid u).edgeFun = toGrid (Hcur.edge.f u))
    (p0 q0 : Fin W × Fin H)
    (hp0 : GridDart.faceOf W H (toGrid d0) = some p0)
    (hq0 : GridDart.faceOf W H (toGrid (Hcur.edge.f d0)) = some q0) :
    ∀ a b : Fin W × Fin H,
      MergedByDel (fun u : (Hcur.deleteEdgeSubtype d0).Dart => toGrid u.val) a b →
        MergedByDel toGrid a b ∨
        (MergedByDel toGrid a p0 ∧ MergedByDel toGrid b q0) ∨
        (MergedByDel toGrid a q0 ∧ MergedByDel toGrid b p0) := by
  let R := MergedByDel toGrid
  let M : Fin W × Fin H → Fin W × Fin H → Prop := fun a b =>
    R a b ∨ (R a p0 ∧ R b q0) ∨ (R a q0 ∧ R b p0)
  have hM_symm : ∀ {a b}, M a b → M b a := by
    intro a b h
    rcases h with hab | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (MergedByDel.symm hab)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  have hM_trans : ∀ {a b c}, M a b → M b c → M a c := by
    intro a b c hab hbc
    rcases hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hbc with h' | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inl (MergedByDel.trans h h')
    · exact Or.inr (Or.inl ⟨MergedByDel.trans h h1', h2'⟩)
    · exact Or.inr (Or.inr ⟨MergedByDel.trans h h1', h2'⟩)
    · exact Or.inr (Or.inl ⟨h1, MergedByDel.trans (MergedByDel.symm h') h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2'⟩)
    · exact Or.inl (MergedByDel.trans h1 (MergedByDel.symm h2'))
    · exact Or.inr (Or.inr ⟨h1, MergedByDel.trans (MergedByDel.symm h') h2⟩)
    · exact Or.inl (MergedByDel.trans h1 (MergedByDel.symm h2'))
    · exact Or.inr (Or.inr ⟨h1, h2'⟩)
  intro a b hab
  induction hab with
  | refl p => exact Or.inl (MergedByDel.refl p)
  | symm _ ih => exact hM_symm ih
  | trans _ _ ih1 ih2 => exact hM_trans ih1 ih2
  | @del a b g hg1 hg2 hno =>
    by_cases hex : ∃ u : Hcur.Dart, toGrid u = g
    · obtain ⟨u, rfl⟩ := hex
      have hu_in : u ∈ [d0, Hcur.edge.f d0] := by
        apply Classical.byContradiction
        intro hnot
        exact hno ⟨⟨u, hnot⟩, rfl⟩
      rcases eq_or_eq_of_mem_pair hu_in with hu_d | hu_b
      · rw [hu_d] at hg1 hg2
        rw [hg1] at hp0; injection hp0 with ha
        rw [hedge d0, hq0] at hg2; injection hg2 with hb
        rw [ha, ← hb]
        exact Or.inr (Or.inl ⟨MergedByDel.refl p0, MergedByDel.refl q0⟩)
      · rw [hu_b] at hg1 hg2
        rw [hg1] at hq0; injection hq0 with ha
        have hee : (toGrid (Hcur.edge.f d0)).edgeFun = toGrid d0 := by
          rw [hedge, Hcur.edge_involution d0]
        rw [← hee] at hp0
        rw [hg2] at hp0; injection hp0 with hb
        rw [ha, hb]
        exact Or.inr (Or.inr ⟨MergedByDel.refl q0, MergedByDel.refl p0⟩)
    · exact Or.inl (MergedByDel.del hg1 hg2 hex)

theorem sameOrbit_of_pixelPath {m : Spec.Map} (D : FinitePixelMap m)
    (Hcur : _root_.Hypermap) [DecidableEq Hcur.Dart] (darts : List Hcur.Dart) (hall : ∀ d : Hcur.Dart, d ∈ darts)
    (toGrid : Hcur.Dart → GridDart D.W D.H)
    (hedge : ∀ u : Hcur.Dart, (toGrid u).edgeFun = toGrid (Hcur.edge.f u))
    (hmerge : ∀ x y : Hcur.Dart, ∀ px py : Fin D.W × Fin D.H,
      GridDart.faceOf D.W D.H (toGrid x) = some px →
      GridDart.faceOf D.W D.H (toGrid y) = some py →
      MergedByDel toGrid px py → SameOrbit Hcur.face x y)
    (hclosed : ∀ u : Hcur.Dart, ∀ r : Fin D.k,
      dartRegion D (toGrid u) = some r →
      dartRegion D (toGrid (Hcur.edge.f u)) = some r →
      SameOrbit Hcur.face u (Hcur.edge.f u))
    (r : Fin D.k) {p q : Fin D.W × Fin D.H} (hpq : PixelPath (D.matte r) p q) :
    ∀ {p0 : Fin D.W × Fin D.H} {x : Hcur.Dart},
      GridDart.faceOf D.W D.H (toGrid x) = some p0 →
      MergedByDel toGrid p0 p →
      ∀ y : Hcur.Dart, GridDart.faceOf D.W D.H (toGrid y) = some q →
      SameOrbit Hcur.face x y := by
  induction hpq with
  | refl a ha =>
    intro p0 x hx hm0 y hy
    exact hmerge x y p0 a hx hy hm0
  | @step a b c ha hadj hbc ih =>
    intro p0 x hx hm0 y hy
    have hsym := @sameOrbit_symm_of_complete _ _ Hcur.face darts hall
    obtain ⟨g, hg1, hg2⟩ := exists_pixelAdj_dart a b hadj
    by_cases hsurv : ∃ u : Hcur.Dart, toGrid u = g
    · obtain ⟨u, rfl⟩ := hsurv
      have hxu : SameOrbit Hcur.face x u := hmerge x u p0 a hx hg1 hm0
      have hb_matte : D.matte r b = true := by
        cases hbc with
        | refl _ hb => exact hb
        | step hb _ _ => exact hb
      have hru : dartRegion D (toGrid u) = some r := dartRegion_eq_some_of_matte D hg1 ha
      have hrue : dartRegion D (toGrid (Hcur.edge.f u)) = some r := by
        rw [← hedge u]; exact dartRegion_eq_some_of_matte D hg2 hb_matte
      have hub : SameOrbit Hcur.face u (Hcur.edge.f u) := hclosed u r hru hrue
      have hue_f : GridDart.faceOf D.W D.H (toGrid (Hcur.edge.f u)) = some b := by
        rw [← hedge u]; exact hg2
      have huy := ih hue_f (MergedByDel.refl b) y hy
      exact sameOrbit_trans Hcur.face hxu (sameOrbit_trans Hcur.face hub huy)
    · have hm0b : MergedByDel toGrid p0 b :=
        MergedByDel.trans hm0 (MergedByDel.del hg1 hg2 hsurv)
      exact ih hx hm0b y hy

theorem contract_and_color {m : Spec.Map} (D : FinitePixelMap m) :
    ∀ (n : Nat) (Hcur : _root_.Hypermap) [DecidableEq Hcur.Dart]
      (darts : List Hcur.Dart) (toGrid : Hcur.Dart → GridDart D.W D.H),
      darts.length ≤ n →
      Math.IsCompleteDarts Hcur darts →
      Math.IsPlanar Hcur darts →
      (∀ u : Hcur.Dart, (toGrid u).edgeFun = toGrid (Hcur.edge.f u)) →
      (∀ g : GridDart D.W D.H, dartRegion D g ≠ dartRegion D g.edgeFun → ∃ u : Hcur.Dart, toGrid u = g) →
      (∀ u v : Hcur.Dart, SameOrbit Hcur.face u v → dartRegion D (toGrid u) = dartRegion D (toGrid v)) →
      (∀ x y : Hcur.Dart, ∀ px py : Fin D.W × Fin D.H,
        GridDart.faceOf D.W D.H (toGrid x) = some px →
        GridDart.faceOf D.W D.H (toGrid y) = some py →
        MergedByDel toGrid px py → SameOrbit Hcur.face x y) →
      ∃ col : Fin D.k → Color,
        ∀ r s : Fin D.k, r ≠ s → Spec.Adjacent m (D.reps r) (D.reps s) → col r ≠ col s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Hcur _ darts toGrid hlen hcomp hplanar hedge hcross hreg_const hmerge
    rcases hcomp with ⟨hnodup, hall, hne⟩
    have hplanar_bool : Hcur.isPlanar darts.length darts = true := hplanar
    by_cases hMore : ∃ d0 ∈ darts,
        Hcur.sameFace d0 (Hcur.edge.f d0) darts.length = false ∧
        ∃ r : Fin D.k, dartRegion D (toGrid d0) = some r ∧
                       dartRegion D (toGrid (Hcur.edge.f d0)) = some r
    · rcases hMore with ⟨d0, hd0, hnb, r, hr1, hr2⟩
      let b0 := Hcur.edge.f d0
      have h_nonbridge : ¬ SameOrbit Hcur.face d0 b0 := by
        intro hso
        have ht := (sameFace_iff_sameOrbit darts hall).mpr hso
        rw [ht] at hnb; cases hnb
      have hd0_ne : b0 ≠ d0 :=
        ((eulerChar_le_two_mul_numComponents Hcur darts hnodup hall (Nat.le_refl _)).2.mp hplanar_bool).2 d0
      let H' := Hcur.deleteEdgeSubtype d0
      let darts' := filterExcise darts [d0, b0]
      let toGrid' : H'.Dart → GridDart D.W D.H := fun u => toGrid u.val
      have hnodup' : darts'.Nodup := filterExcise_nodup darts [d0, b0] hnodup
      have hall' : ∀ x : H'.Dart, x ∈ darts' := fun x => mem_filterExcise darts [d0, b0] x (hall x.val)
      have hlt_len : darts'.length < darts.length :=
        filterExcise_length_lt darts [d0, b0] hd0 (List.Mem.head _)
      have hcross' : ∀ g : GridDart D.W D.H,
          dartRegion D g ≠ dartRegion D g.edgeFun → ∃ u : H'.Dart, toGrid' u = g := by
        intro g hgne
        obtain ⟨u, hu⟩ := hcross g hgne
        have hnot : ¬ u ∈ [d0, b0] := by
          intro hmem
          rcases eq_or_eq_of_mem_pair hmem with rfl | rfl
          · apply hgne
            rw [← hu, hedge u, hr1, hr2]
          · apply hgne
            rw [← hu, hedge (Hcur.edge.f d0), Hcur.edge_involution d0, hr2, hr1]
        exact ⟨⟨u, hnot⟩, hu⟩
      have hne' : darts' ≠ [] := by
        obtain ⟨g_out, _, hgp, hgm, hg_ne⟩ := exists_boundary_dart D r
        have hdiff : dartRegion D g_out ≠ dartRegion D g_out.edgeFun := by
          rw [dartRegion_eq_some_of_matte D hgp hgm]; exact fun h => hg_ne h.symm
        obtain ⟨u_out, _⟩ := hcross' g_out hdiff
        intro hnil
        have := hall' u_out
        rw [hnil] at this; cases this
      have hplanar' : Math.IsPlanar H' darts' :=
        deleteEdgeSubtype_isPlanar Hcur darts hnodup hall (Nat.le_refl _) hplanar_bool d0 hd0_ne
          darts' hnodup' hall' (Nat.le_refl _)
      have hedge' : ∀ u : H'.Dart, (toGrid' u).edgeFun = toGrid' (H'.edge.f u) := by
        intro u
        dsimp only [toGrid']
        rw [deleteEdgeSubtype_edge_val Hcur d0 u, hedge u.val]
      have hreg_const' : ∀ u v : H'.Dart,
          SameOrbit H'.face u v → dartRegion D (toGrid' u) = dartRegion D (toGrid' v) := by
        intro u v huv
        have hiff := (sameOrbit_deleteEdge_face_iff_nonbridge d0 darts hall h_nonbridge u v).mp huv
        rcases hiff with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hreg_const u.val v.val h
        · rw [hreg_const _ _ h1, hreg_const _ _ h2, hr1, hr2]
        · rw [hreg_const _ _ h1, hreg_const _ _ h2, hr2, hr1]
      have hmerge' : ∀ x y : H'.Dart, ∀ px py : Fin D.W × Fin D.H,
          GridDart.faceOf D.W D.H (toGrid' x) = some px →
          GridDart.faceOf D.W D.H (toGrid' y) = some py →
          MergedByDel toGrid' px py → SameOrbit H'.face x y := by
        obtain ⟨p0, hp0, _⟩ := dartRegion_some_imp_matte D hr1
        obtain ⟨q0, hq0, _⟩ := dartRegion_some_imp_matte D hr2
        have hsym := @sameOrbit_symm_of_complete _ _ Hcur.face darts hall
        intro x y px py hx hy hm
        have hsplit := mergedByDel_deleteEdge Hcur d0 toGrid hedge p0 q0 hp0 hq0 px py hm
        refine (sameOrbit_deleteEdge_face_iff_nonbridge d0 darts hall h_nonbridge x y).mpr ?_
        rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hmerge x.val y.val px py hx hy h)
        · exact Or.inr (Or.inl ⟨hmerge x.val d0 px p0 hx hp0 h1, hsym (hmerge b0 y.val q0 py hq0 hy (MergedByDel.symm h2))⟩)
        · exact Or.inr (Or.inr ⟨hmerge x.val b0 px q0 hx hq0 h1, hsym (hmerge d0 y.val p0 py hp0 hy (MergedByDel.symm h2))⟩)
      exact ih darts'.length (by omega) H' darts' toGrid' (Nat.le_refl _)
        ⟨hnodup', hall', hne'⟩ hplanar' hedge' hcross' hreg_const' hmerge'
    · obtain ⟨hcol, hcol_face, hcol_edge⟩ :=
        planar_four_color_of_nonbridge darts.length Hcur darts (Nat.le_refl _) ⟨hnodup, hall, hne⟩ hplanar
      have hclosed : ∀ u : Hcur.Dart, ∀ r : Fin D.k,
          dartRegion D (toGrid u) = some r →
          dartRegion D (toGrid (Hcur.edge.f u)) = some r →
          SameOrbit Hcur.face u (Hcur.edge.f u) := by
        intro u r hr1 hr2
        cases hsf : Hcur.sameFace u (Hcur.edge.f u) darts.length with
        | true => exact (sameFace_iff_sameOrbit darts hall).mp hsf
        | false =>
          exfalso; exact hMore ⟨u, hall u, hsf, r, hr1, hr2⟩
      have hrep_data : ∀ r : Fin D.k,
          Σ' (u : Hcur.Dart) (p : Fin D.W × Fin D.H),
            GridDart.faceOf D.W D.H (toGrid u) = some p ∧ D.matte r p = true := by
        intro r
        classical
        have hex : ∃ (u : Hcur.Dart) (p : Fin D.W × Fin D.H),
            GridDart.faceOf D.W D.H (toGrid u) = some p ∧ D.matte r p = true := by
          obtain ⟨g, p, hgp, hgm, hgne⟩ := exists_boundary_dart D r
          have hdiff : dartRegion D g ≠ dartRegion D g.edgeFun := by
            rw [dartRegion_eq_some_of_matte D hgp hgm]; exact fun h => hgne h.symm
          obtain ⟨u, hu⟩ := hcross g hdiff
          exact ⟨u, p, by rw [hu]; exact hgp, hgm⟩
        let u := Classical.choose hex
        have hpu := Classical.choose_spec hex
        let p := Classical.choose hpu
        exact ⟨u, p, Classical.choose_spec hpu⟩
      refine ⟨fun r => hcol (hrep_data r).1, fun r s hrs hadj heq => ?_⟩
      obtain ⟨p, q, hmp, hmq, hpq⟩ := D.matte_adj r s hrs hadj
      obtain ⟨g, hgp, hgq⟩ := exists_pixelAdj_dart p q hpq
      have hdiff : dartRegion D g ≠ dartRegion D g.edgeFun := by
        rw [dartRegion_eq_some_of_matte D hgp hmp, dartRegion_eq_some_of_matte D hgq hmq]
        intro h; injection h with h'; exact hrs h'
      obtain ⟨w, hw⟩ := hcross g hdiff
      have hwg : GridDart.faceOf D.W D.H (toGrid w) = some p := by rw [hw]; exact hgp
      have hweg : GridDart.faceOf D.W D.H (toGrid (Hcur.edge.f w)) = some q := by
        rw [← hedge w, hw]; exact hgq
      let pr_u := (hrep_data r).1
      let pr_p := (hrep_data r).2.1
      have hpr_f := (hrep_data r).2.2.1
      have hpr_m := (hrep_data r).2.2.2
      have hpath_r := D.matte_conn r pr_p p hpr_m hmp
      have horb_r : SameOrbit Hcur.face pr_u w :=
        sameOrbit_of_pixelPath D Hcur darts hall toGrid hedge hmerge hclosed r
          hpath_r hpr_f (MergedByDel.refl pr_p) w hwg
      let ps_u := (hrep_data s).1
      let ps_p := (hrep_data s).2.1
      have hps_f := (hrep_data s).2.2.1
      have hps_m := (hrep_data s).2.2.2
      have hpath_s := D.matte_conn s ps_p q hps_m hmq
      have horb_s : SameOrbit Hcur.face ps_u (Hcur.edge.f w) :=
        sameOrbit_of_pixelPath D Hcur darts hall toGrid hedge hmerge hclosed s
          hpath_s hps_f (MergedByDel.refl ps_p) (Hcur.edge.f w) hweg
      have hcw : hcol w = hcol pr_u := sameOrbit_face_const hcol_face horb_r
      have hcew : hcol (Hcur.edge.f w) = hcol ps_u := sameOrbit_face_const hcol_face horb_s
      have hnb_w : Hcur.sameFace w (Hcur.edge.f w) darts.length = false := by
        cases hsf : Hcur.sameFace w (Hcur.edge.f w) darts.length with
        | false => rfl
        | true =>
          exfalso
          have hso := (sameFace_iff_sameOrbit darts hall).mp hsf
          have hreg := hreg_const w (Hcur.edge.f w) hso
          rw [dartRegion_eq_some_of_matte D hwg hmp, dartRegion_eq_some_of_matte D hweg hmq] at hreg
          injection hreg with hrs'; exact hrs hrs'
      have hne_col := hcol_edge w hnb_w
      change hcol pr_u = hcol ps_u at heq
      rw [hcw, hcew, ← heq] at hne_col
      exact hne_col rfl

def colorToFin4 : Color → Fin 4
  | .c0 => ⟨0, by decide⟩
  | .c1 => ⟨1, by decide⟩
  | .c2 => ⟨2, by decide⟩
  | .c3 => ⟨3, by decide⟩

theorem colorToFin4_inj {a b : Color} (h : colorToFin4 a = colorToFin4 b) : a = b := by
  cases a <;> cases b <;> simp_all [colorToFin4]

/-- Every finite simple planar map (`SimpleMap m` with `AtMostRegions n m`) is 4-colorable. -/
theorem four_color_real_plane_finite {m : Spec.Map} {n : Nat}
    (hm : Spec.SimpleMap m) (hFin : Spec.AtMostRegions n m) :
    Spec.ColorableWith 4 m := by
  let D := buildDiscretization hm hFin
  let H0 := gridHypermap D.W D.H D.W_pos D.H_pos
  let darts := gridDarts D.W D.H
  have hcomp : Math.IsCompleteDarts H0 darts :=
    ⟨gridDarts_nodup D.W D.H, gridDarts_complete D.W D.H, gridDarts_ne_nil D.W D.H D.W_pos⟩
  have hpl : Math.IsPlanar H0 darts := gridHypermap_isPlanar D.W D.H D.W_pos D.H_pos
  have hmerge0 : ∀ x y : GridDart D.W D.H, ∀ px py : Fin D.W × Fin D.H,
      GridDart.faceOf D.W D.H x = some px →
      GridDart.faceOf D.W D.H y = some py →
      MergedByDel (fun u => u) px py → SameOrbit H0.face x y := by
    intro x y px py hx hy hm_del
    have hpeq : ∀ a b, MergedByDel (fun u : GridDart D.W D.H => u) a b → a = b := by
      intro a b hab
      induction hab with
      | refl _ => rfl
      | del _ _ hno => exfalso; exact hno ⟨_, rfl⟩
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    obtain rfl := hpeq px py hm_del
    exact gridHypermap_sameFace_of_faceOf D.W D.H D.W_pos D.H_pos x y px hx hy
  obtain ⟨col, hcol⟩ := contract_and_color D darts.length H0 darts id (Nat.le_refl _) hcomp hpl
    (fun _ => rfl) (fun g _ => ⟨g, rfl⟩)
    (fun u v huv => by
      dsimp only [dartRegion, id]; rw [GridDart.faceOf_sameOrbit_face D.W D.H D.W_pos D.H_pos u v huv])
    hmerge0
  exact colorable4_of_fin_coloring hm.toPlainMap D (fun r => colorToFin4 (col r))
    (fun r s hrs hadj h => hcol r s hrs hadj (colorToFin4_inj h))

end RealPlane
