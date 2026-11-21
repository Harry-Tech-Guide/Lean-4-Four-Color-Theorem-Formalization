module

public import FourColorTheorem.RealPlane.DedekindReal

@[expose] public section

/-!
# Rectangle Connectivity and Dyadic Box Chains (`RectConnectivity.lean`)

Develops basic plane topology on `Spec.Point` (`Spec.Real × Spec.Real`):
- Open and closed rectangles (`Spec.OpenRect`, `ClosedRect`)
- Finite intersections of open sets (`isOpen_inter`, `isOpen_list_inter`)
- Full Dedekind completeness connectivity of `OpenRect` (`openRect_isConnected`)
- Dyadic boxes (`DyadicBox`) with scale refinement (`DyadicBox.refine`) and
  strictly contained safe dyadic boxes inside any open set
- Closed dyadic-box disjointness characterization and the clopen dyadic box-chain
  theorem (`exists_safe_box_chain`) for any `Spec.IsOpen` and `Spec.IsConnected` region.
-/

namespace RealPlane

open Spec

/-! ## 1. Open/Closed Rectangles and Open Set Operations -/

/-- Closed coordinate rectangle `[x1, x2] × [y1, y2]`. -/
def ClosedRect (x1 x2 y1 y2 : Spec.Real) : Spec.Region :=
  fun (x, y) => Real.le x1 x ∧ Real.le x x2 ∧ Real.le y1 y ∧ Real.le y y2

theorem openRect_isOpen (x1 x2 y1 y2 : Spec.Real) :
    Spec.IsOpen (Spec.OpenRect x1 x2 y1 y2) :=
  fun _ hz => ⟨x1, x2, y1, y2, hz, fun _ hw => hw⟩

theorem openRect_subset_closedRect {x1 x2 y1 y2 : Spec.Real} {w : Spec.Point}
    (hw : Spec.OpenRect x1 x2 y1 y2 w) : ClosedRect x1 x2 y1 y2 w :=
  ⟨real_le_of_lt hw.1, real_le_of_lt hw.2.1, real_le_of_lt hw.2.2.1, real_le_of_lt hw.2.2.2⟩

theorem closure_mono {r1 r2 : Spec.Region} {z : Spec.Point}
    (hsub : ∀ w, r1 w → r2 w) (hcl : Spec.Closure r1 z) : Spec.Closure r2 z :=
  fun u hu hzu => let ⟨w, hw, hr⟩ := hcl u hu hzu; ⟨w, hw, hsub w hr⟩

theorem not_closure_of_openRect {r : Spec.Region} {x1 x2 y1 y2 : Spec.Real} {z : Spec.Point}
    (hz : Spec.OpenRect x1 x2 y1 y2 z) (hdisj : ∀ w, Spec.OpenRect x1 x2 y1 y2 w → ¬ r w) :
    ¬ Spec.Closure r z := by
  intro hcl
  rcases hcl (Spec.OpenRect x1 x2 y1 y2) (openRect_isOpen x1 x2 y1 y2) hz with ⟨w, hw, hr⟩
  exact hdisj w hw hr

theorem isOpen_inter {r1 r2 : Spec.Region} (h1 : Spec.IsOpen r1) (h2 : Spec.IsOpen r2) :
    Spec.IsOpen (fun z => r1 z ∧ r2 z) := by
  intro z ⟨hz1, hz2⟩
  rcases h1 z hz1 with ⟨a1, a2, b1, b2, ⟨ha1, ha2, hb1, hb2⟩, hsub1⟩
  rcases h2 z hz2 with ⟨c1, c2, d1, d2, ⟨hc1, hc2, hd1, hd2⟩, hsub2⟩
  refine ⟨Real.max a1 c1, Real.min a2 c2, Real.max b1 d1, Real.min b2 d2,
    ⟨real_max_lt ha1 hc1, real_lt_min ha2 hc2, real_max_lt hb1 hd1, real_lt_min hb2 hd2⟩,
    fun w hw => ?_⟩
  refine ⟨hsub1 w ⟨real_lt_of_le_of_lt (real_le_max_left a1 c1) hw.1,
                 real_lt_of_lt_of_le hw.2.1 (real_min_le_left a2 c2),
                 real_lt_of_le_of_lt (real_le_max_left b1 d1) hw.2.2.1,
                 real_lt_of_lt_of_le hw.2.2.2 (real_min_le_left b2 d2)⟩,
          hsub2 w ⟨real_lt_of_le_of_lt (real_le_max_right a1 c1) hw.1,
                 real_lt_of_lt_of_le hw.2.1 (real_min_le_right a2 c2),
                 real_lt_of_le_of_lt (real_le_max_right b1 d1) hw.2.2.1,
                 real_lt_of_lt_of_le hw.2.2.2 (real_min_le_right b2 d2)⟩⟩

theorem isOpen_list_inter {z : Spec.Point} :
    ∀ (L : List Spec.Region), (∀ r ∈ L, Spec.IsOpen r ∧ r z) →
      ∃ x1 x2 y1 y2 : Spec.Real, Spec.OpenRect x1 x2 y1 y2 z ∧
        ∀ r ∈ L, ∀ w, Spec.OpenRect x1 x2 y1 y2 w → r w
  | [], _ => by
    rcases real_exists_lt z.1 with ⟨x1, hx1⟩
    rcases real_exists_gt z.1 with ⟨x2, hx2⟩
    rcases real_exists_lt z.2 with ⟨y1, hy1⟩
    rcases real_exists_gt z.2 with ⟨y2, hy2⟩
    exact ⟨x1, x2, y1, y2, ⟨hx1, hx2, hy1, hy2⟩, fun _ h => by cases h⟩
  | r :: rs, hL => by
    have hr := hL r (List.Mem.head rs)
    rcases hr.1 z hr.2 with ⟨a1, a2, b1, b2, ⟨ha1, ha2, hb1, hb2⟩, hsub1⟩
    rcases isOpen_list_inter rs (fun q hq => hL q (List.Mem.tail r hq)) with
      ⟨c1, c2, d1, d2, ⟨hc1, hc2, hd1, hd2⟩, hsub2⟩
    refine ⟨Real.max a1 c1, Real.min a2 c2, Real.max b1 d1, Real.min b2 d2,
      ⟨real_max_lt ha1 hc1, real_lt_min ha2 hc2, real_max_lt hb1 hd1, real_lt_min hb2 hd2⟩,
      fun q hq w hw => ?_⟩
    cases hq with
    | head _ =>
      exact hsub1 w ⟨real_lt_of_le_of_lt (real_le_max_left a1 c1) hw.1,
        real_lt_of_lt_of_le hw.2.1 (real_min_le_left a2 c2),
        real_lt_of_le_of_lt (real_le_max_left b1 d1) hw.2.2.1,
        real_lt_of_lt_of_le hw.2.2.2 (real_min_le_left b2 d2)⟩
    | tail _ hq' =>
      exact hsub2 q hq' w ⟨real_lt_of_le_of_lt (real_le_max_right a1 c1) hw.1,
        real_lt_of_lt_of_le hw.2.1 (real_min_le_right a2 c2),
        real_lt_of_le_of_lt (real_le_max_right b1 d1) hw.2.2.1,
        real_lt_of_lt_of_le hw.2.2.2 (real_min_le_right b2 d2)⟩

theorem closure_openRect_of_le {x1 x2 y1 y2 px py : Spec.Real}
    (hx12 : Spec.Real.lt x1 x2) (hy12 : Spec.Real.lt y1 y2)
    (hx1 : Real.le x1 px) (hx2 : Real.le px x2)
    (hy1 : Real.le y1 py) (hy2 : Real.le py y2) :
    Spec.Closure (Spec.OpenRect x1 x2 y1 y2) (px, py) := by
  intro u hu hup
  rcases hu (px, py) hup with ⟨a1, a2, b1, b2, ⟨ha1, ha2, hb1, hb2⟩, hsub⟩
  have hloX : Spec.Real.lt (Real.max a1 x1) (Real.min a2 x2) := by
    apply real_max_lt
    · exact real_lt_min (real_lt_trans ha1 ha2) (real_lt_of_lt_of_le ha1 hx2)
    · exact real_lt_min (real_lt_of_le_of_lt hx1 ha2) hx12
  have hloY : Spec.Real.lt (Real.max b1 y1) (Real.min b2 y2) := by
    apply real_max_lt
    · exact real_lt_min (real_lt_trans hb1 hb2) (real_lt_of_lt_of_le hb1 hy2)
    · exact real_lt_min (real_lt_of_le_of_lt hy1 hb2) hy12
  rcases exists_rat_between hloX with ⟨qx, hqx1, hqx2⟩
  rcases exists_rat_between hloY with ⟨qy, hqy1, hqy2⟩
  refine ⟨(Real.ofRat qx, Real.ofRat qy), hsub _ ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact real_lt_of_le_of_lt (real_le_max_left a1 x1) hqx1
  · exact real_lt_of_lt_of_le hqx2 (real_min_le_left a2 x2)
  · exact real_lt_of_le_of_lt (real_le_max_left b1 y1) hqy1
  · exact real_lt_of_lt_of_le hqy2 (real_min_le_left b2 y2)
  · exact real_lt_of_le_of_lt (real_le_max_right a1 x1) hqx1
  · exact real_lt_of_lt_of_le hqx2 (real_min_le_right a2 x2)
  · exact real_lt_of_le_of_lt (real_le_max_right b1 y1) hqy1
  · exact real_lt_of_lt_of_le hqy2 (real_min_le_right b2 y2)

/-! ## 2. Segment and Open-Rectangle Connectivity -/

theorem horiz_segment_connected {px qx py : Spec.Real} (hpq : Real.le px qx)
    {u v : Spec.Region} (hu : Spec.IsOpen u) (hv : Spec.IsOpen v)
    (hcov : ∀ t, Real.le px t → Real.le t qx → u (t, py) ∨ v (t, py))
    (hup : u (px, py)) (hvq : v (qx, py)) :
    ∃ x, Real.le px x ∧ Real.le x qx ∧ u (x, py) ∧ v (x, py) := by
  let S : Spec.Real → Prop := fun x => Real.le px x ∧ Real.le x qx ∧ ∀ t, Real.le px t → Real.le t x → u (t, py)
  have hpx_S : S px := ⟨real_le_refl px, hpq, fun t h1 h2 => by
    have heq : t = px := real_le_antisymm h2 h1
    simpa [heq] using hup⟩
  have hS_ne : ∃ x, S x := ⟨px, hpx_S⟩
  have hS_bdd : ∃ b, ∀ x, S x → Real.le x b := ⟨qx, fun _ hx => hx.2.1⟩
  rcases real_has_sup S hS_ne hS_bdd with ⟨s, hs_ub, hs_lub⟩
  have hps : Real.le px s := hs_ub px hpx_S
  have hsq : Real.le s qx := hs_lub qx (fun _ hx => hx.2.1)
  rcases hcov s hps hsq with hus | hvs
  · rcases hu (s, py) hus with ⟨x1, x2, y1, y2, ⟨hx1, hx2, hy1, hy2⟩, hsub⟩
    rcases real_lt_or_ge s qx with hlt_sq | hge_qs
    · exfalso
      have hlo : Spec.Real.lt s (Real.min x2 qx) := real_lt_min hx2 hlt_sq
      rcases exists_rat_between hlo with ⟨qr, hsr, hrmin⟩
      let r := Real.ofRat qr
      have hrS : S r := by
        refine ⟨real_le_trans hps (real_le_of_lt hsr), real_le_of_lt (real_lt_of_lt_of_le hrmin (real_min_le_right x2 qx)), ?_⟩
        intro t hpt htr
        rcases real_lt_or_ge t s with hts | hst
        · have hnot : ¬ Real.le s t := by rw [real_le_iff_not_lt]; exact fun h => h hts
          have hex : ∃ x, S x ∧ Spec.Real.lt t x := by
            apply Classical.byContradiction
            intro hno; apply hnot; apply hs_lub t
            intro x hx; rw [real_le_iff_not_lt]; exact fun hlt => hno ⟨x, hx, hlt⟩
          rcases hex with ⟨x, hx, htx⟩
          exact hx.2.2 t hpt (real_le_of_lt htx)
        · exact hsub (t, py) ⟨real_lt_of_lt_of_le hx1 hst,
            real_lt_of_le_of_lt htr (real_lt_of_lt_of_le hrmin (real_min_le_left x2 qx)), hy1, hy2⟩
      exact real_lt_irrefl s (real_lt_of_lt_of_le hsr (hs_ub r hrS))
    · have hsq_eq : s = qx := real_le_antisymm hsq hge_qs
      exact ⟨qx, hpq, real_le_refl qx, by rw [← hsq_eq]; exact hus, hvq⟩
  · rcases hv (s, py) hvs with ⟨x1, x2, y1, y2, ⟨hx1, hx2, hy1, hy2⟩, hsub⟩
    rcases real_lt_or_ge px s with hpxs | hspx
    · have hlo : Spec.Real.lt (Real.max px x1) s := real_max_lt hpxs hx1
      rcases exists_rat_between hlo with ⟨qt, hqt1, hqt2⟩
      let t := Real.ofRat qt
      have hts : Spec.Real.lt t s := hqt2
      have hex : ∃ x, S x ∧ Spec.Real.lt t x := by
        have hnot : ¬ Real.le s t := by rw [real_le_iff_not_lt]; exact fun h => h hts
        apply Classical.byContradiction
        intro hno; apply hnot; apply hs_lub t
        intro x hx; rw [real_le_iff_not_lt]; exact fun hlt => hno ⟨x, hx, hlt⟩
      rcases hex with ⟨x, hx, htx⟩
      have hpt : Real.le px t := real_le_of_lt (real_lt_of_le_of_lt (real_le_max_left px x1) hqt1)
      have htq : Real.le t qx := real_le_trans (real_le_of_lt hts) hsq
      refine ⟨t, hpt, htq, hx.2.2 t hpt (real_le_of_lt htx), hsub (t, py) ⟨?_, ?_, hy1, hy2⟩⟩
      · exact real_lt_of_le_of_lt (real_le_max_right px x1) hqt1
      · exact real_lt_trans hts hx2
    · have hps_eq : px = s := real_le_antisymm hps hspx
      rw [← hps_eq] at hvs
      exact ⟨px, real_le_refl px, hpq, hup, hvs⟩

theorem vert_segment_connected {px py qy : Spec.Real} (hpq : Real.le py qy)
    {u v : Spec.Region} (hu : Spec.IsOpen u) (hv : Spec.IsOpen v)
    (hcov : ∀ t, Real.le py t → Real.le t qy → u (px, t) ∨ v (px, t))
    (hup : u (px, py)) (hvq : v (px, qy)) :
    ∃ y, Real.le py y ∧ Real.le y qy ∧ u (px, y) ∧ v (px, y) := by
  let u' : Spec.Region := fun z => u (z.2, z.1)
  let v' : Spec.Region := fun z => v (z.2, z.1)
  have hu' : Spec.IsOpen u' := fun (y, x) hyx => by
    rcases hu (x, y) hyx with ⟨x1, x2, y1, y2, ⟨hx1, hx2, hy1, hy2⟩, hsub⟩
    exact ⟨y1, y2, x1, x2, ⟨hy1, hy2, hx1, hx2⟩, fun (yw, xw) hw => hsub (xw, yw) ⟨hw.2.2.1, hw.2.2.2, hw.1, hw.2.1⟩⟩
  have hv' : Spec.IsOpen v' := fun (y, x) hyx => by
    rcases hv (x, y) hyx with ⟨x1, x2, y1, y2, ⟨hx1, hx2, hy1, hy2⟩, hsub⟩
    exact ⟨y1, y2, x1, x2, ⟨hy1, hy2, hx1, hx2⟩, fun (yw, xw) hw => hsub (xw, yw) ⟨hw.2.2.1, hw.2.2.2, hw.1, hw.2.1⟩⟩
  exact horiz_segment_connected hpq hu' hv' (fun t h1 h2 => hcov t h1 h2) hup hvq

theorem openRect_isConnected (x1 x2 y1 y2 : Spec.Real) :
    Spec.IsConnected (Spec.OpenRect x1 x2 y1 y2) := by
  intro u v hu hv hcov ⟨⟨px, py⟩, hpR, hpu⟩ ⟨⟨qx, qy⟩, hqR, hqv⟩
  have hmid : (∀ w, Spec.OpenRect x1 x2 y1 y2 w → u w ∧ v w → False) → False := by
    intro hdisj
    have hqxpy_u : u (qx, py) := by
      rcases real_lt_or_ge qx px with hqp | hpq
      · cases Classical.em (u (qx, py)) with
        | inl h => exact h
        | inr hnu =>
          have hvq_py : v (qx, py) := (hcov (qx, py) ⟨hqR.1, hqR.2.1, hpR.2.2.1, hpR.2.2.2⟩).elim (fun h => absurd h hnu) id
          exfalso
          have ⟨x, hx1, hx2, hux, hvx⟩ := horiz_segment_connected (real_le_of_lt hqp) hv hu
            (fun t ht1 ht2 => (hcov (t, py) ⟨real_lt_of_lt_of_le hqR.1 ht1, real_lt_of_le_of_lt ht2 hpR.2.1, hpR.2.2.1, hpR.2.2.2⟩).symm)
            hvq_py hpu
          exact hdisj (x, py) ⟨real_lt_of_lt_of_le hqR.1 hx1, real_lt_of_le_of_lt hx2 hpR.2.1, hpR.2.2.1, hpR.2.2.2⟩ ⟨hvx, hux⟩
      · cases Classical.em (u (qx, py)) with
        | inl h => exact h
        | inr hnu =>
          have hvq_py : v (qx, py) := (hcov (qx, py) ⟨hqR.1, hqR.2.1, hpR.2.2.1, hpR.2.2.2⟩).elim (fun h => absurd h hnu) id
          exfalso
          have ⟨x, hx1, hx2, hux, hvx⟩ := horiz_segment_connected hpq hu hv
            (fun t ht1 ht2 => hcov (t, py) ⟨real_lt_of_lt_of_le hpR.1 ht1, real_lt_of_le_of_lt ht2 hqR.2.1, hpR.2.2.1, hpR.2.2.2⟩)
            hpu hvq_py
          exact hdisj (x, py) ⟨real_lt_of_lt_of_le hpR.1 hx1, real_lt_of_le_of_lt hx2 hqR.2.1, hpR.2.2.1, hpR.2.2.2⟩ ⟨hux, hvx⟩
    rcases real_lt_or_ge qy py with hqp | hpq
    · have ⟨y, hy1, hy2, hvy, huy⟩ := vert_segment_connected (real_le_of_lt hqp) hv hu
        (fun t ht1 ht2 => (hcov (qx, t) ⟨hqR.1, hqR.2.1, real_lt_of_lt_of_le hqR.2.2.1 ht1, real_lt_of_le_of_lt ht2 hpR.2.2.2⟩).symm)
        hqv hqxpy_u
      exact hdisj (qx, y) ⟨hqR.1, hqR.2.1, real_lt_of_lt_of_le hqR.2.2.1 hy1, real_lt_of_le_of_lt hy2 hpR.2.2.2⟩ ⟨huy, hvy⟩
    · have ⟨y, hy1, hy2, huy, hvy⟩ := vert_segment_connected hpq hu hv
        (fun t ht1 ht2 => hcov (qx, t) ⟨hqR.1, hqR.2.1, real_lt_of_lt_of_le hpR.2.2.1 ht1, real_lt_of_le_of_lt ht2 hqR.2.2.2⟩)
        hqxpy_u hqv
      exact hdisj (qx, y) ⟨hqR.1, hqR.2.1, real_lt_of_lt_of_le hpR.2.2.1 hy1, real_lt_of_le_of_lt hy2 hqR.2.2.2⟩ ⟨huy, hvy⟩
  exact Classical.byContradiction fun hno => hmid fun w hw ⟨huw, hvw⟩ => hno ⟨w, hw, huw, hvw⟩

/-! ## 3. Dyadic Boxes and Scale Refinement -/

/-- A non-empty dyadic rectangle `(x1/2^s, x2/2^s) × (y1/2^s, y2/2^s)`. -/
structure DyadicBox where
  x1 : Int
  x2 : Int
  y1 : Int
  y2 : Int
  s  : Nat
  hx : x1 < x2
  hy : y1 < y2

def DyadicBox.rx1 (B : DyadicBox) : Spec.Real := Real.ofRat (dyadic B.x1 B.s)
def DyadicBox.rx2 (B : DyadicBox) : Spec.Real := Real.ofRat (dyadic B.x2 B.s)
def DyadicBox.ry1 (B : DyadicBox) : Spec.Real := Real.ofRat (dyadic B.y1 B.s)
def DyadicBox.ry2 (B : DyadicBox) : Spec.Real := Real.ofRat (dyadic B.y2 B.s)

def DyadicBox.openRect (B : DyadicBox) : Spec.Region :=
  Spec.OpenRect B.rx1 B.rx2 B.ry1 B.ry2

def DyadicBox.closedRect (B : DyadicBox) : Spec.Region :=
  ClosedRect B.rx1 B.rx2 B.ry1 B.ry2

theorem DyadicBox.rx1_lt_rx2 (B : DyadicBox) : Spec.Real.lt B.rx1 B.rx2 := by
  unfold DyadicBox.rx1 DyadicBox.rx2
  rw [ofRat_lt_iff, dyadic_lt_iff_same]
  exact B.hx

theorem DyadicBox.ry1_lt_ry2 (B : DyadicBox) : Spec.Real.lt B.ry1 B.ry2 := by
  unfold DyadicBox.ry1 DyadicBox.ry2
  rw [ofRat_lt_iff, dyadic_lt_iff_same]
  exact B.hy

theorem DyadicBox.openRect_nonempty (B : DyadicBox) : ∃ z : Spec.Point, B.openRect z := by
  let mx := Real.ofRat (dyadic (2 * B.x1 + 1) (B.s + 1))
  let my := Real.ofRat (dyadic (2 * B.y1 + 1) (B.s + 1))
  have hxlo : Spec.Real.lt B.rx1 mx := by
    unfold DyadicBox.rx1
    rw [ofRat_lt_iff, dyadic_eq_shift B.x1 B.s 1, dyadic_lt_iff_same]
    have h2 : Int.ofNat (2 ^ 1) = 2 := by decide
    rw [h2]; omega
  have hxhi : Spec.Real.lt mx B.rx2 := by
    unfold DyadicBox.rx2
    rw [ofRat_lt_iff, dyadic_eq_shift B.x2 B.s 1, dyadic_lt_iff_same]
    have h2 : Int.ofNat (2 ^ 1) = 2 := by decide
    rw [h2]; have := B.hx; omega
  have hylo : Spec.Real.lt B.ry1 my := by
    unfold DyadicBox.ry1
    rw [ofRat_lt_iff, dyadic_eq_shift B.y1 B.s 1, dyadic_lt_iff_same]
    have h2 : Int.ofNat (2 ^ 1) = 2 := by decide
    rw [h2]; omega
  have hyhi : Spec.Real.lt my B.ry2 := by
    unfold DyadicBox.ry2
    rw [ofRat_lt_iff, dyadic_eq_shift B.y2 B.s 1, dyadic_lt_iff_same]
    have h2 : Int.ofNat (2 ^ 1) = 2 := by decide
    rw [h2]; have := B.hy; omega
  exact ⟨(mx, my), hxlo, hxhi, hylo, hyhi⟩

theorem DyadicBox.openRect_isOpen (B : DyadicBox) : Spec.IsOpen B.openRect :=
  RealPlane.openRect_isOpen B.rx1 B.rx2 B.ry1 B.ry2

theorem DyadicBox.openRect_isConnected (B : DyadicBox) : Spec.IsConnected B.openRect :=
  RealPlane.openRect_isConnected B.rx1 B.rx2 B.ry1 B.ry2

theorem DyadicBox.openRect_subset_closedRect (B : DyadicBox) {z : Spec.Point}
    (hz : B.openRect z) : B.closedRect z :=
  RealPlane.openRect_subset_closedRect hz

theorem DyadicBox.closure_openRect (B : DyadicBox) {z : Spec.Point}
    (hz : B.closedRect z) : Spec.Closure B.openRect z :=
  closure_openRect_of_le B.rx1_lt_rx2 B.ry1_lt_ry2 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2

/-- Refine a dyadic box `B` to scale `N ≥ B.s` preserving both its open and closed rectangles. -/
def DyadicBox.refine (B : DyadicBox) (N : Nat) (_hN : B.s ≤ N) : DyadicBox where
  x1 := B.x1 * Int.ofNat (2 ^ (N - B.s))
  x2 := B.x2 * Int.ofNat (2 ^ (N - B.s))
  y1 := B.y1 * Int.ofNat (2 ^ (N - B.s))
  y2 := B.y2 * Int.ofNat (2 ^ (N - B.s))
  s  := N
  hx := Int.mul_lt_mul_of_pos_right B.hx (Int.natCast_pos.mpr (Nat.pow_pos (by decide)))
  hy := Int.mul_lt_mul_of_pos_right B.hy (Int.natCast_pos.mpr (Nat.pow_pos (by decide)))

theorem DyadicBox.refine_rx1 (B : DyadicBox) (N : Nat) (hN : B.s ≤ N) :
    (B.refine N hN).rx1 = B.rx1 := by
  unfold DyadicBox.rx1 DyadicBox.refine
  dsimp
  have hd := dyadic_eq_shift B.x1 B.s (N - B.s)
  rw [Nat.add_sub_of_le hN] at hd
  exact congrArg Real.ofRat hd.symm

theorem DyadicBox.refine_rx2 (B : DyadicBox) (N : Nat) (hN : B.s ≤ N) :
    (B.refine N hN).rx2 = B.rx2 := by
  unfold DyadicBox.rx2 DyadicBox.refine
  dsimp
  have hd := dyadic_eq_shift B.x2 B.s (N - B.s)
  rw [Nat.add_sub_of_le hN] at hd
  exact congrArg Real.ofRat hd.symm

theorem DyadicBox.refine_ry1 (B : DyadicBox) (N : Nat) (hN : B.s ≤ N) :
    (B.refine N hN).ry1 = B.ry1 := by
  unfold DyadicBox.ry1 DyadicBox.refine
  dsimp
  have hd := dyadic_eq_shift B.y1 B.s (N - B.s)
  rw [Nat.add_sub_of_le hN] at hd
  exact congrArg Real.ofRat hd.symm

theorem DyadicBox.refine_ry2 (B : DyadicBox) (N : Nat) (hN : B.s ≤ N) :
    (B.refine N hN).ry2 = B.ry2 := by
  unfold DyadicBox.ry2 DyadicBox.refine
  dsimp
  have hd := dyadic_eq_shift B.y2 B.s (N - B.s)
  rw [Nat.add_sub_of_le hN] at hd
  exact congrArg Real.ofRat hd.symm

theorem DyadicBox.refine_openRect (B : DyadicBox) (N : Nat) (hN : B.s ≤ N) :
    (B.refine N hN).openRect = B.openRect := by
  unfold DyadicBox.openRect
  rw [B.refine_rx1 N hN, B.refine_rx2 N hN, B.refine_ry1 N hN, B.refine_ry2 N hN]

theorem DyadicBox.refine_closedRect (B : DyadicBox) (N : Nat) (hN : B.s ≤ N) :
    (B.refine N hN).closedRect = B.closedRect := by
  unfold DyadicBox.closedRect
  rw [B.refine_rx1 N hN, B.refine_rx2 N hN, B.refine_ry1 N hN, B.refine_ry2 N hN]

/-- Every point inside an open rectangle lies in the open interior of a dyadic box
    whose entire closed hull lies strictly inside the open rectangle. -/
theorem exists_dyadicBox_strictly_inside_openRect {x1 x2 y1 y2 : Spec.Real} {z : Spec.Point}
    (hz : Spec.OpenRect x1 x2 y1 y2 z) :
    ∃ B : DyadicBox, B.openRect z ∧ ∀ w, B.closedRect w → Spec.OpenRect x1 x2 y1 y2 w := by
  rcases exists_dyadic_between_real hz.1 with ⟨kx1, sx1, hx1a, hx1b⟩
  rcases exists_dyadic_between_real hz.2.1 with ⟨kx2, sx2, hx2a, hx2b⟩
  rcases exists_dyadic_between_real hz.2.2.1 with ⟨ky1, sy1, hy1a, hy1b⟩
  rcases exists_dyadic_between_real hz.2.2.2 with ⟨ky2, sy2, hy2a, hy2b⟩
  let s := Nat.max (Nat.max sx1 sx2) (Nat.max sy1 sy2)
  have hsx1 : sx1 ≤ s := Nat.le_trans (Nat.le_max_left sx1 sx2) (Nat.le_max_left _ _)
  have hsx2 : sx2 ≤ s := Nat.le_trans (Nat.le_max_right sx1 sx2) (Nat.le_max_left _ _)
  have hsy1 : sy1 ≤ s := Nat.le_trans (Nat.le_max_left sy1 sy2) (Nat.le_max_right _ _)
  have hsy2 : sy2 ≤ s := Nat.le_trans (Nat.le_max_right sy1 sy2) (Nat.le_max_right _ _)
  let X1 : Int := kx1 * Int.ofNat (2 ^ (s - sx1))
  let X2 : Int := kx2 * Int.ofNat (2 ^ (s - sx2))
  let Y1 : Int := ky1 * Int.ofNat (2 ^ (s - sy1))
  let Y2 : Int := ky2 * Int.ofNat (2 ^ (s - sy2))
  have hX1eq : dyadic kx1 sx1 = dyadic X1 s := by
    have hd := dyadic_eq_shift kx1 sx1 (s - sx1)
    rwa [Nat.add_sub_of_le hsx1] at hd
  have hX2eq : dyadic kx2 sx2 = dyadic X2 s := by
    have hd := dyadic_eq_shift kx2 sx2 (s - sx2)
    rwa [Nat.add_sub_of_le hsx2] at hd
  have hY1eq : dyadic ky1 sy1 = dyadic Y1 s := by
    have hd := dyadic_eq_shift ky1 sy1 (s - sy1)
    rwa [Nat.add_sub_of_le hsy1] at hd
  have hY2eq : dyadic ky2 sy2 = dyadic Y2 s := by
    have hd := dyadic_eq_shift ky2 sy2 (s - sy2)
    rwa [Nat.add_sub_of_le hsy2] at hd
  have hX : X1 < X2 := by
    have hlt := real_lt_trans hx1b hx2a
    rw [hX1eq, hX2eq, ofRat_lt_iff, dyadic_lt_iff_same] at hlt
    exact hlt
  have hY : Y1 < Y2 := by
    have hlt := real_lt_trans hy1b hy2a
    rw [hY1eq, hY2eq, ofRat_lt_iff, dyadic_lt_iff_same] at hlt
    exact hlt
  let B : DyadicBox := { x1 := X1, x2 := X2, y1 := Y1, y2 := Y2, s := s, hx := hX, hy := hY }
  refine ⟨B, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show Spec.Real.lt (Real.ofRat (dyadic X1 s)) z.1; rwa [← hX1eq]
    · show Spec.Real.lt z.1 (Real.ofRat (dyadic X2 s)); rwa [← hX2eq]
    · show Spec.Real.lt (Real.ofRat (dyadic Y1 s)) z.2; rwa [← hY1eq]
    · show Spec.Real.lt z.2 (Real.ofRat (dyadic Y2 s)); rwa [← hY2eq]
  · intro w hw
    have hx1' : Spec.Real.lt x1 B.rx1 := by show Spec.Real.lt x1 (Real.ofRat (dyadic X1 s)); rwa [← hX1eq]
    have hx2' : Spec.Real.lt B.rx2 x2 := by show Spec.Real.lt (Real.ofRat (dyadic X2 s)) x2; rwa [← hX2eq]
    have hy1' : Spec.Real.lt y1 B.ry1 := by show Spec.Real.lt y1 (Real.ofRat (dyadic Y1 s)); rwa [← hY1eq]
    have hy2' : Spec.Real.lt B.ry2 y2 := by show Spec.Real.lt (Real.ofRat (dyadic Y2 s)) y2; rwa [← hY2eq]
    exact ⟨real_lt_of_lt_of_le hx1' hw.1, real_lt_of_le_of_lt hw.2.1 hx2',
           real_lt_of_lt_of_le hy1' hw.2.2.1, real_lt_of_le_of_lt hw.2.2.2 hy2'⟩

/-- Any point in an open region lies in the open interior of a safe dyadic box whose closure lies in `R`. -/
theorem exists_safe_dyadicBox_of_isOpen {R : Spec.Region} (hOpen : Spec.IsOpen R)
    {z : Spec.Point} (hz : R z) :
    ∃ B : DyadicBox, B.openRect z ∧ ∀ w, B.closedRect w → R w := by
  rcases hOpen z hz with ⟨x1, x2, y1, y2, hzR, hsub⟩
  rcases exists_dyadicBox_strictly_inside_openRect hzR with ⟨B, hzB, hBsub⟩
  exact ⟨B, hzB, fun w hw => hsub w (hBsub w hw)⟩

theorem not_closure_iff_exists_dyadicBox {R : Spec.Region} {z : Spec.Point} :
    ¬ Spec.Closure R z ↔ ∃ B : DyadicBox, B.openRect z ∧ ∀ w, B.closedRect w → ¬ R w := by
  constructor
  · intro hnot
    have hEx : ∃ u : Spec.Region, Spec.IsOpen u ∧ u z ∧ ∀ w, u w → ¬ R w := by
      apply Classical.byContradiction
      intro hno
      apply hnot
      intro u hu huz
      apply Classical.byContradiction
      intro hnoW
      exact hno ⟨u, hu, huz, fun w hw hr => hnoW ⟨w, hw, hr⟩⟩
    rcases hEx with ⟨u, hu, huz, hdisj⟩
    rcases exists_safe_dyadicBox_of_isOpen hu huz with ⟨B, hzB, hBsub⟩
    exact ⟨B, hzB, fun w hw => hdisj w (hBsub w hw)⟩
  · rintro ⟨B, hzB, hdisj⟩ hcl
    rcases hcl B.openRect B.openRect_isOpen hzB with ⟨w, hw, hr⟩
    exact hdisj w (B.openRect_subset_closedRect hw) hr

/-- Disjoint closed dyadic boxes are strictly separated in at least one coordinate. -/
theorem dyadicBox_closed_disjoint_iff (B1 B2 : DyadicBox) :
    (∀ w, ¬ (B1.closedRect w ∧ B2.closedRect w)) ↔
      Spec.Real.lt B1.rx2 B2.rx1 ∨ Spec.Real.lt B2.rx2 B1.rx1 ∨
      Spec.Real.lt B1.ry2 B2.ry1 ∨ Spec.Real.lt B2.ry2 B1.ry1 := by
  constructor
  · intro hdisj
    apply Classical.byContradiction
    intro hno
    have hx12 : Real.le B2.rx1 B1.rx2 := by rw [real_le_iff_not_lt]; exact fun h => hno (Or.inl h)
    have hx21 : Real.le B1.rx1 B2.rx2 := by rw [real_le_iff_not_lt]; exact fun h => hno (Or.inr (Or.inl h))
    have hy12 : Real.le B2.ry1 B1.ry2 := by rw [real_le_iff_not_lt]; exact fun h => hno (Or.inr (Or.inr (Or.inl h)))
    have hy21 : Real.le B1.ry1 B2.ry2 := by rw [real_le_iff_not_lt]; exact fun h => hno (Or.inr (Or.inr (Or.inr h)))
    let px := Real.max B1.rx1 B2.rx1
    let py := Real.max B1.ry1 B2.ry1
    have hpx1 : Real.le B1.rx1 px := real_le_max_left _ _
    have hpx2 : Real.le B2.rx1 px := real_le_max_right _ _
    have hpx1' : Real.le px B1.rx2 := fun q hq => by
      rcases hq with hq | hq
      · exact real_le_of_lt B1.rx1_lt_rx2 q hq
      · exact hx12 q hq
    have hpx2' : Real.le px B2.rx2 := fun q hq => by
      rcases hq with hq | hq
      · exact hx21 q hq
      · exact real_le_of_lt B2.rx1_lt_rx2 q hq
    have hpy1 : Real.le B1.ry1 py := real_le_max_left _ _
    have hpy2 : Real.le B2.ry1 py := real_le_max_right _ _
    have hpy1' : Real.le py B1.ry2 := fun q hq => by
      rcases hq with hq | hq
      · exact real_le_of_lt B1.ry1_lt_ry2 q hq
      · exact hy12 q hq
    have hpy2' : Real.le py B2.ry2 := fun q hq => by
      rcases hq with hq | hq
      · exact hy21 q hq
      · exact real_le_of_lt B2.ry1_lt_ry2 q hq
    exact hdisj (px, py) ⟨⟨hpx1, hpx1', hpy1, hpy1'⟩, ⟨hpx2, hpx2', hpy2, hpy2'⟩⟩
  · rintro (h | h | h | h) w ⟨h1, h2⟩
    · exact real_lt_irrefl B2.rx1 (real_lt_of_le_of_lt h2.1 (real_lt_of_le_of_lt h1.2.1 h))
    · exact real_lt_irrefl B1.rx1 (real_lt_of_le_of_lt h1.1 (real_lt_of_le_of_lt h2.2.1 h))
    · exact real_lt_irrefl B2.ry1 (real_lt_of_le_of_lt h2.2.2.1 (real_lt_of_le_of_lt h1.2.2.2 h))
    · exact real_lt_irrefl B1.ry1 (real_lt_of_le_of_lt h1.2.2.1 (real_lt_of_le_of_lt h2.2.2.2 h))

/-- Two open dyadic boxes overlap iff their projections overlap on both axes. -/
theorem dyadicBox_open_overlap_iff (B1 B2 : DyadicBox) :
    (∃ w : Spec.Point, B1.openRect w ∧ B2.openRect w) ↔
      Spec.Real.lt B1.rx1 B2.rx2 ∧ Spec.Real.lt B2.rx1 B1.rx2 ∧
      Spec.Real.lt B1.ry1 B2.ry2 ∧ Spec.Real.lt B2.ry1 B1.ry2 := by
  constructor
  · rintro ⟨w, h1, h2⟩
    exact ⟨real_lt_trans h1.1 h2.2.1, real_lt_trans h2.1 h1.2.1,
           real_lt_trans h1.2.2.1 h2.2.2.2, real_lt_trans h2.2.2.1 h1.2.2.2⟩
  · rintro ⟨hx12, hx21, hy12, hy21⟩
    have hxlo : Spec.Real.lt (Real.max B1.rx1 B2.rx1) (Real.min B1.rx2 B2.rx2) :=
      real_max_lt (real_lt_min B1.rx1_lt_rx2 hx12) (real_lt_min hx21 B2.rx1_lt_rx2)
    have hylo : Spec.Real.lt (Real.max B1.ry1 B2.ry1) (Real.min B1.ry2 B2.ry2) :=
      real_max_lt (real_lt_min B1.ry1_lt_ry2 hy12) (real_lt_min hy21 B2.ry1_lt_ry2)
    rcases exists_rat_between hxlo with ⟨qx, hqx1, hqx2⟩
    rcases exists_rat_between hylo with ⟨qy, hqy1, hqy2⟩
    refine ⟨(Real.ofRat qx, Real.ofRat qy), ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · exact real_lt_of_le_of_lt (real_le_max_left _ _) hqx1
    · exact real_lt_of_lt_of_le hqx2 (real_min_le_left _ _)
    · exact real_lt_of_le_of_lt (real_le_max_left _ _) hqy1
    · exact real_lt_of_lt_of_le hqy2 (real_min_le_left _ _)
    · exact real_lt_of_le_of_lt (real_le_max_right _ _) hqx1
    · exact real_lt_of_lt_of_le hqx2 (real_min_le_right _ _)
    · exact real_lt_of_le_of_lt (real_le_max_right _ _) hqy1
    · exact real_lt_of_lt_of_le hqy2 (real_min_le_right _ _)

/-! ## 4. Clopen Dyadic Box-Chain Theorem -/

/-- A non-empty list of dyadic boxes `[B₀, ..., Bₘ]` such that each consecutive pair
    shares a point in their open interiors. -/
inductive DyadicBoxChain : List DyadicBox → Prop
  | single (B : DyadicBox) : DyadicBoxChain [B]
  | cons (B1 B2 : DyadicBox) (rest : List DyadicBox)
      (hOverlap : ∃ w, B1.openRect w ∧ B2.openRect w)
      (hRest : DyadicBoxChain (B2 :: rest)) : DyadicBoxChain (B1 :: B2 :: rest)

theorem dyadicBoxChain_ne_nil : ∀ {L : List DyadicBox}, DyadicBoxChain L → L ≠ []
  | _, .single _ => List.cons_ne_nil _ _
  | _, .cons _ _ _ _ _ => List.cons_ne_nil _ _

theorem list_mem_of_getLast?_eq_some {α : Type} :
    ∀ {L : List α} {x : α}, L.getLast? = some x → x ∈ L
  | [], _, h => by cases h
  | [a], x, h => by
    have ha : a = x := Option.some.inj (by simpa using h)
    rw [← ha]; exact List.Mem.head []
  | a :: b :: tl, x, h =>
    List.Mem.tail a (list_mem_of_getLast?_eq_some (L := b :: tl) (by simpa [List.getLast?] using h))

theorem list_getLast?_append_singleton {α : Type} (x : α) :
    ∀ (L : List α), (L ++ [x]).getLast? = some x
  | [] => rfl
  | [a] => rfl
  | a :: b :: tl => by
    simpa [List.cons_append, List.getLast?] using list_getLast?_append_singleton x (b :: tl)

theorem dyadicBoxChain_append_single {Bz : DyadicBox} :
    ∀ {L : List DyadicBox}, DyadicBoxChain L →
      (∀ Bl, L.getLast? = some Bl → ∃ w, Bl.openRect w ∧ Bz.openRect w) →
      DyadicBoxChain (L ++ [Bz])
  | [B], .single _, hLast =>
    DyadicBoxChain.cons B Bz [] (hLast B rfl) (DyadicBoxChain.single Bz)
  | B1 :: B2 :: rest, .cons _ _ _ h12 hRest, hLast => by
    have hLast' : ∀ Bl, (B2 :: rest).getLast? = some Bl → ∃ w, Bl.openRect w ∧ Bz.openRect w := by
      intro Bl hBl
      apply hLast Bl
      simpa [List.getLast?] using hBl
    exact DyadicBoxChain.cons B1 B2 (rest ++ [Bz]) h12 (dyadicBoxChain_append_single hRest hLast')

/-- Complete specification of a safe dyadic box chain connecting `p` to `q` in `R`. -/
def SafeBoxPath (R : Spec.Region) (p q : Spec.Point) (L : List DyadicBox) : Prop :=
  DyadicBoxChain L ∧
  (∀ B ∈ L, ∀ w, B.closedRect w → R w) ∧
  (∀ B0, L.head? = some B0 → B0.openRect p) ∧
  (∀ Bl, L.getLast? = some Bl → Bl.openRect q)

/-- Every open connected region `R` admits a finite chain of safe dyadic boxes connecting
    any two points `p, q ∈ R`. -/
theorem exists_safe_box_chain {R : Spec.Region} (hOpen : Spec.IsOpen R) (hConn : Spec.IsConnected R)
    {p q : Spec.Point} (hp : R p) (hq : R q) :
    ∃ L : List DyadicBox, SafeBoxPath R p q L := by
  let A : Spec.Region := fun z => R z ∧ ∃ L : List DyadicBox, SafeBoxPath R p z L
  have hOpenA : Spec.IsOpen A := by
    intro z ⟨_, L, hChain, hSafe, hHead, hLast⟩
    have hne : L ≠ [] := dyadicBoxChain_ne_nil hChain
    have hexLast : ∃ Bl, L.getLast? = some Bl := by
      cases L with
      | nil => exact absurd rfl hne
      | cons hd tl =>
        exact ⟨(hd :: tl).getLast (List.cons_ne_nil hd tl), List.getLast?_eq_some_getLast (List.cons_ne_nil hd tl)⟩
    rcases hexLast with ⟨Bl, hBl⟩
    have hzBl : Bl.openRect z := hLast Bl hBl
    have hBl_safe : ∀ w, Bl.closedRect w → R w := hSafe Bl (list_mem_of_getLast?_eq_some hBl)
    refine ⟨Bl.rx1, Bl.rx2, Bl.ry1, Bl.ry2, hzBl, fun w hw => ?_⟩
    refine ⟨hBl_safe w (Bl.openRect_subset_closedRect hw), L, hChain, hSafe, hHead, fun Bl' hBl' => ?_⟩
    have heq : Bl = Bl' := Option.some.inj (hBl.symm.trans hBl')
    rw [← heq]; exact hw
  have hOpenNA : Spec.IsOpen (fun z => R z ∧ ¬ A z) := by
    intro z ⟨hzR, hzNA⟩
    rcases exists_safe_dyadicBox_of_isOpen hOpen hzR with ⟨Bz, hzBz, hBzSafe⟩
    refine ⟨Bz.rx1, Bz.rx2, Bz.ry1, Bz.ry2, hzBz, fun w hw => ⟨hBzSafe w (Bz.openRect_subset_closedRect hw), ?_⟩⟩
    intro ⟨_, L, hChain, hSafe, hHead, hLast⟩
    apply hzNA
    refine ⟨hzR, L ++ [Bz], dyadicBoxChain_append_single hChain (fun Bl hBl => ⟨w, hLast Bl hBl, hw⟩), ?_, ?_, ?_⟩
    · intro B hB
      rcases List.mem_append.mp hB with hB1 | hB2
      · exact hSafe B hB1
      · rcases List.mem_singleton.mp hB2 with rfl
        exact hBzSafe
    · intro B0 hB0
      have hne : L ≠ [] := dyadicBoxChain_ne_nil hChain
      cases L with
      | nil => exact absurd rfl hne
      | cons hd tl =>
        have hhd : hd = B0 := Option.some.inj (by simpa using hB0)
        rw [← hhd]
        exact hHead hd rfl
    · intro Bl hBl
      have heq : Bz = Bl := Option.some.inj ((list_getLast?_append_singleton Bz L).symm.trans hBl)
      rw [← heq]; exact hzBz
  have hpA : A p := by
    rcases exists_safe_dyadicBox_of_isOpen hOpen hp with ⟨B0, hpB0, hB0Safe⟩
    refine ⟨hp, [B0], DyadicBoxChain.single B0, ?_, ?_, ?_⟩
    · intro B hB
      rcases List.mem_singleton.mp hB with rfl
      exact hB0Safe
    · intro B hB; have heq := Option.some.inj hB; rw [← heq]; exact hpB0
    · intro B hB; have heq := Option.some.inj hB; rw [← heq]; exact hpB0
  have hAq : A q := by
    apply Classical.byContradiction
    intro hNAq
    have hcov : ∀ z, R z → A z ∨ (R z ∧ ¬ A z) := fun z hzR =>
      (Classical.em (A z)).elim Or.inl (fun hn => Or.inr ⟨hzR, hn⟩)
    rcases hConn A (fun z => R z ∧ ¬ A z) hOpenA hOpenNA hcov ⟨p, hp, hpA⟩ ⟨q, hq, hq, hNAq⟩ with
      ⟨w, _, hwA, _, hwNA⟩
    exact hwNA hwA
  exact hAq.2

end RealPlane
