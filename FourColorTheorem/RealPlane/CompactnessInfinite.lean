module

public import FourColorTheorem.RealPlane.GridToHypermap

@[expose] public section

/-!
# Countable Hitting Sequence and König Compactness for Infinite `SimpleMap` (`CompactnessInfinite.lean`)

Lifts `four_color_real_plane_finite` (Layer 3) to arbitrary `Spec.SimpleMap m` (possibly
with unbounded or infinitely many regions):
1. **Density (`rep_hits_inMap`):** Every `z` with `Spec.inMap m z` shares its region with
   some rational point `rep k` (`k : Nat`).
2. **Finite Prefix Maps (`restrictMap n m`):** Preserves `Spec.SimpleMap`, `Spec.AtMostRegions n`,
   `Spec.notCorner`, and `Spec.Adjacent` cleanly from bottom up.
3. **König's 4-Way Tree Lemma (`konig_four_coloring`):** Extracts a globally consistent
   assignment `φ : Nat → Spec.Color` and constructs `k : Spec.Map` witnessing `Spec.ColorableWith 4 m`,
   exporting `RealPlane.four_color_real_plane`.
-/

namespace RealPlane

open Spec

/-! ## 1. Countable Rational Hitting Sequence -/

theorem rep_hits_inMap {m : Spec.Map} (hm : Spec.SimpleMap m)
    {z : Spec.Point} (hz : Spec.inMap m z) : ∃ i : Nat, m (rep i) z := by
  rcases hm.isOpen z z hz with ⟨x1, x2, y1, y2, ⟨hx1, hx2, hy1, hy2⟩, hsub⟩
  have hx12 : Spec.Real.lt x1 x2 := real_lt_trans hx1 hx2
  have hy12 : Spec.Real.lt y1 y2 := real_lt_trans hy1 hy2
  rcases exists_rep_in_openRect x1 x2 y1 y2 hx12 hy12 with ⟨i, hi⟩
  exact ⟨i, hm.symm z (rep i) (hsub (rep i) hi)⟩

/-! ## 2. Finite Prefix Restriction `restrictMap n m` -/

/-- Restriction of `m` to the regions intersecting `{rep 0, ..., rep (n - 1)}`. -/
def restrictMap (n : Nat) (m : Spec.Map) : Spec.Map :=
  fun z1 z2 => m z1 z2 ∧ ∃ i : Nat, i < n ∧ m (rep i) z1

theorem restrictMap_sub {n : Nat} {m : Spec.Map} {z1 z2 : Spec.Point}
    (h : restrictMap n m z1 z2) : m z1 z2 :=
  h.1

theorem restrictMap_eq_full_of_in {n : Nat} {m : Spec.Map}
    {z : Spec.Point} (hz : ∃ i : Nat, i < n ∧ m (rep i) z) :
    ∀ w : Spec.Point, restrictMap n m z w ↔ m z w := by
  intro w
  exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩

theorem restrictMap_inMap_iff {n : Nat} {m : Spec.Map}
    (z : Spec.Point) :
    Spec.inMap (restrictMap n m) z ↔ Spec.inMap m z ∧ ∃ i : Nat, i < n ∧ m (rep i) z := by
  exact ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

theorem restrictMap_plainMap {n : Nat} {m : Spec.Map} (hm : Spec.PlainMap m) :
    Spec.PlainMap (restrictMap n m) where
  symm z1 z2 h := ⟨hm.symm z1 z2 h.1,
    let ⟨i, hi, hir⟩ := h.2
    ⟨i, hi, hm.trans (rep i) z1 z2 hir h.1⟩⟩
  trans z1 z2 z3 h12 h23 := ⟨hm.trans z1 z2 z3 h12.1 h23.1, h12.2⟩

theorem restrictMap_simpleMap (n : Nat) {m : Spec.Map} (hm : Spec.SimpleMap m) :
    Spec.SimpleMap (restrictMap n m) where
  toPlainMap := restrictMap_plainMap hm.toPlainMap
  isOpen z := by
    intro w hw
    rcases hm.isOpen z w hw.1 with ⟨x1, x2, y1, y2, hwR, hsub⟩
    exact ⟨x1, x2, y1, y2, hwR, fun u hu => ⟨hsub u hu, hw.2⟩⟩
  isConnected z := by
    intro u v hu hv hcov ⟨w1, hw1, hu1⟩ ⟨w2, hw2, hv2⟩
    have hzw1 : m z w1 := hw1.1
    rcases hm.isConnected z u v hu hv
      (fun w hw => hcov w ⟨hw, hw1.2⟩)
      ⟨w1, hzw1, hu1⟩ ⟨w2, hw2.1, hv2⟩ with ⟨w, hzw, hwu, hwv⟩
    exact ⟨w, ⟨hzw, hw1.2⟩, hwu, hwv⟩

theorem restrictMap_atMostRegions (n : Nat) {m : Spec.Map} (hm : Spec.PlainMap m) :
    Spec.AtMostRegions n (restrictMap n m) := by
  refine ⟨rep, fun z hz => ?_⟩
  rcases hz.2 with ⟨i, hi, hir⟩
  have hrep_in : m (rep i) (rep i) := hm.trans (rep i) z (rep i) hir (hm.symm _ _ hir)
  exact ⟨i, hi, hir, i, hi, hrep_in⟩

theorem restrictMap_notCorner {n : Nat} {m : Spec.Map} (hm : Spec.PlainMap m)
    {b : Spec.Point} (hb : Spec.notCorner m b) :
    Spec.notCorner (restrictMap n m) b := by
  rcases hb with ⟨f, hf⟩
  refine ⟨f, fun z hz => ?_⟩
  have hmz : Spec.cornerMap m b z z :=
    ⟨hz.1.1, closure_mono (fun _ h => h.1) hz.2⟩
  rcases hf z hmz with ⟨i, hi, hfi⟩
  refine ⟨i, hi, ?_, ?_⟩
  · rcases hz.1.2 with ⟨j, hj, hjz⟩
    exact ⟨hfi.1, j, hj, hm.trans (rep j) z (f i) hjz (hm.symm _ _ hfi.1)⟩
  · have hEq : restrictMap n m (f i) = restrictMap n m z := by
      funext w
      apply propext
      rcases hz.1.2 with ⟨j, hj, hjz⟩
      have hjfi : m (rep j) (f i) := hm.trans (rep j) z (f i) hjz (hm.symm _ _ hfi.1)
      constructor
      · intro hw; exact ⟨hm.trans z (f i) w (hm.symm _ _ hfi.1) hw.1, j, hj, hjz⟩
      · intro hw; exact ⟨hm.trans (f i) z w hfi.1 hw.1, j, hj, hjfi⟩
    rw [hEq]
    exact hz.2

theorem restrictMap_adjacent {n : Nat} {m : Spec.Map} (hm : Spec.PlainMap m)
    {z1 z2 : Spec.Point} (hadj : Spec.Adjacent m z1 z2)
    (hz1 : ∃ i < n, m (rep i) z1) (hz2 : ∃ i < n, m (rep i) z2) :
    Spec.Adjacent (restrictMap n m) z1 z2 := by
  rcases hadj with ⟨b, hb, hcl1, hcl2⟩
  refine ⟨b, restrictMap_notCorner hm hb, ?_, ?_⟩
  · exact closure_mono (fun w hw => ⟨hw, hz1⟩) hcl1
  · exact closure_mono (fun w hw => ⟨hw, hz2⟩) hcl2

/-! ## 3. Canonical Prefix Coloring Extraction and König's 4-Way Tree Lemma -/

noncomputable def pickColor (k : Spec.Map) (f : Nat → Spec.Point) (z : Spec.Point) : Spec.Color :=
  letI := Classical.propDecidable
  if k (f 0) z then Spec.Color.c0
  else if k (f 1) z then Spec.Color.c1
  else if k (f 2) z then Spec.Color.c2
  else Spec.Color.c3

def colorToNat : Spec.Color → Nat
  | Spec.Color.c0 => 0
  | Spec.Color.c1 => 1
  | Spec.Color.c2 => 2
  | Spec.Color.c3 => 3

def natToColor : Nat → Spec.Color
  | 0 => Spec.Color.c0
  | 1 => Spec.Color.c1
  | 2 => Spec.Color.c2
  | _ => Spec.Color.c3

theorem colorToNat_lt (c : Spec.Color) : colorToNat c < 4 := by
  cases c <;> decide

theorem natToColor_colorToNat (c : Spec.Color) : natToColor (colorToNat c) = c := by
  cases c <;> rfl

theorem nat_eq_three_of_lt_four {i : Nat} (hi : i < 4)
    (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) : i = 3 := by
  omega

theorem pickColor_const {k : Spec.Map} (hk : Spec.PlainMap k) (f : Nat → Spec.Point)
    {z1 z2 : Spec.Point} (h : k z1 z2) :
    pickColor k f z1 = pickColor k f z2 := by
  letI := Classical.propDecidable
  have heqv : ∀ c : Nat, k (f c) z1 ↔ k (f c) z2 := fun c =>
    ⟨fun hz => hk.trans (f c) z1 z2 hz h,
     fun hz => hk.trans (f c) z2 z1 hz (hk.symm z1 z2 h)⟩
  dsimp only [pickColor]
  simp only [heqv 0, heqv 1, heqv 2]

theorem pickColor_spec {k : Spec.Map} (f : Nat → Spec.Point) {z : Spec.Point}
    (hex : ∃ i : Nat, i < 4 ∧ k (f i) z) :
    k (f (colorToNat (pickColor k f z))) z := by
  letI := Classical.propDecidable
  dsimp only [pickColor]
  by_cases h0 : k (f 0) z
  · rw [if_pos' h0]; exact h0
  · rw [if_neg' h0]
    by_cases h1 : k (f 1) z
    · rw [if_pos' h1]; exact h1
    · rw [if_neg' h1]
      by_cases h2 : k (f 2) z
      · rw [if_pos' h2]; exact h2
      · rw [if_neg' h2]
        rcases hex with ⟨i, hi, hki⟩
        have hi3 : i = 3 := by
          by_cases he0 : i = 0; · subst he0; exact absurd hki h0
          by_cases he1 : i = 1; · subst he1; exact absurd hki h1
          by_cases he2 : i = 2; · subst he2; exact absurd hki h2
          exact nat_eq_three_of_lt_four hi he0 he1 he2
        subst hi3; exact hki

theorem pickColor_inj_k {k : Spec.Map} (hk : Spec.PlainMap k) (f : Nat → Spec.Point)
    (hf : ∀ w : Spec.Point, Spec.inMap k w → ∃ i : Nat, i < 4 ∧ k (f i) w)
    {z1 z2 : Spec.Point} (hz1 : Spec.inMap k z1) (hz2 : Spec.inMap k z2)
    (heq : pickColor k f z1 = pickColor k f z2) :
    k z1 z2 := by
  let c := colorToNat (pickColor k f z1)
  have h1 : k (f c) z1 := pickColor_spec f (hf z1 hz1)
  have h2 : k (f c) z2 := by
    change k (f (colorToNat (pickColor k f z1))) z2
    rw [heq]
    exact pickColor_spec f (hf z2 hz2)
  exact hk.trans z1 (f c) z2 (hk.symm (f c) z1 h1) h2

def ValidPrefix (m : Spec.Map) (n : Nat) (v : Fin n → Spec.Color) : Prop :=
  ∀ i j : Fin n,
    (m (rep i.val) (rep j.val) → v i = v j) ∧
    (Spec.inMap m (rep i.val) → Spec.inMap m (rep j.val) →
      Spec.Adjacent m (rep i.val) (rep j.val) → ¬ m (rep i.val) (rep j.val) → v i ≠ v j)

theorem validPrefix_mono {m : Spec.Map} {n N : Nat} (hle : n ≤ N) {w : Fin N → Spec.Color}
    (hw : ValidPrefix m N w) :
    ValidPrefix m n (fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩) := by
  intro i j
  exact hw ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩

theorem validPrefix_of_finite {m : Spec.Map} (hm : Spec.SimpleMap m) (n : Nat) :
    ∃ v : Fin n → Spec.Color, ValidPrefix m n v := by
  obtain ⟨k, hcol, f, hf⟩ := four_color_real_plane_finite (restrictMap_simpleMap n hm)
    (restrictMap_atMostRegions n hm.toPlainMap)
  refine ⟨fun i => pickColor k f (rep i.val), fun i j => ?_⟩
  constructor
  · intro hij
    have hii : m (rep i.val) (rep i.val) :=
      hm.trans (rep i.val) (rep j.val) (rep i.val) hij (hm.symm _ _ hij)
    have hrm : restrictMap n m (rep i.val) (rep j.val) := ⟨hij, i.val, i.isLt, hii⟩
    exact pickColor_const hcol.toPlainMap f (hcol.covers _ _ hrm)
  · intro hii hjj hadj hne heq
    have hrmi : restrictMap n m (rep i.val) (rep i.val) := ⟨hii, i.val, i.isLt, hii⟩
    have hrmj : restrictMap n m (rep j.val) (rep j.val) := ⟨hjj, j.val, j.isLt, hjj⟩
    have hki : Spec.inMap k (rep i.val) := hcol.covers _ _ hrmi
    have hkj : Spec.inMap k (rep j.val) := hcol.covers _ _ hrmj
    have hkij : k (rep i.val) (rep j.val) := pickColor_inj_k hcol.toPlainMap f hf hki hkj heq
    have hadj_r : Spec.Adjacent (restrictMap n m) (rep i.val) (rep j.val) :=
      restrictMap_adjacent hm.toPlainMap hadj ⟨i.val, i.isLt, hii⟩ ⟨j.val, j.isLt, hjj⟩
    exact hne (hcol.proper_adj _ _ hkij hadj_r).1

def snocFin {n : Nat} (v : Fin n → Spec.Color) (c : Spec.Color) : Fin (n + 1) → Spec.Color :=
  fun i => if h : i.val < n then v ⟨i.val, h⟩ else c

def Extendable (m : Spec.Map) (n : Nat) (v : Fin n → Spec.Color) : Prop :=
  ∀ (N : Nat) (hle : n ≤ N), ∃ w : Fin N → Spec.Color,
    ValidPrefix m N w ∧ ∀ i : Fin n, w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ = v i

theorem extendable_zero {m : Spec.Map} (hm : Spec.SimpleMap m) :
    Extendable m 0 (fun i => Fin.elim0 i) := by
  intro N _
  obtain ⟨w, hw⟩ := validPrefix_of_finite hm N
  exact ⟨w, hw, fun i => Fin.elim0 i⟩

theorem extendable_step {m : Spec.Map} {n : Nat} {v : Fin n → Spec.Color}
    (hv : Extendable m n v) :
    ∃ c : Spec.Color, Extendable m (n + 1) (snocFin v c) := by
  apply Classical.byContradiction
  intro hno
  have hbad : ∀ c : Spec.Color, ∃ N : Nat, n + 1 ≤ N ∧
      ∀ w : Fin N → Spec.Color, ValidPrefix m N w →
        ∀ hleN : n + 1 ≤ N,
          ¬ (∀ i : Fin (n + 1), w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hleN⟩ = snocFin v c i) := by
    intro c
    apply Classical.byContradiction
    intro hc
    apply hno
    refine ⟨c, fun N hle => ?_⟩
    apply Classical.byContradiction
    intro hne
    exact hc ⟨N, hle, fun w hw _ hmatch => hne ⟨w, hw, hmatch⟩⟩
  let N0 := Classical.choose (hbad Spec.Color.c0)
  have hN0 := Classical.choose_spec (hbad Spec.Color.c0)
  let N1 := Classical.choose (hbad Spec.Color.c1)
  have hN1 := Classical.choose_spec (hbad Spec.Color.c1)
  let N2 := Classical.choose (hbad Spec.Color.c2)
  have hN2 := Classical.choose_spec (hbad Spec.Color.c2)
  let N3 := Classical.choose (hbad Spec.Color.c3)
  have hN3 := Classical.choose_spec (hbad Spec.Color.c3)
  let Nmax := max (max N0 N1) (max N2 N3)
  have hle0 : N0 ≤ Nmax := Nat.le_trans (Nat.le_max_left N0 N1) (Nat.le_max_left _ _)
  have hle1 : N1 ≤ Nmax := Nat.le_trans (Nat.le_max_right N0 N1) (Nat.le_max_left _ _)
  have hle2 : N2 ≤ Nmax := Nat.le_trans (Nat.le_max_left N2 N3) (Nat.le_max_right _ _)
  have hle3 : N3 ≤ Nmax := Nat.le_trans (Nat.le_max_right N2 N3) (Nat.le_max_right _ _)
  have hn_le : n ≤ Nmax := Nat.le_trans (Nat.le_trans (Nat.le_succ n) hN0.1) hle0
  obtain ⟨w, hw_val, hw_ext⟩ := hv Nmax hn_le
  have hn_lt : n < Nmax := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans hN0.1 hle0)
  let c := w ⟨n, hn_lt⟩
  have restrict_contra : ∀ (Nk : Nat) (hk : n + 1 ≤ Nk) (hle : Nk ≤ Nmax) (ck : Spec.Color),
      (∀ u : Fin Nk → Spec.Color, ValidPrefix m Nk u →
        ∀ hleN : n + 1 ≤ Nk,
          ¬ (∀ i : Fin (n + 1), u ⟨i.val, Nat.lt_of_lt_of_le i.isLt hleN⟩ = snocFin v ck i)) →
      c = ck → False := by
    intro Nk hk hle ck hNk hceq
    let u : Fin Nk → Spec.Color := fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩
    refine hNk u (validPrefix_mono hle hw_val) hk (fun i => ?_)
    dsimp only [u, snocFin]
    by_cases hin : i.val < n
    · rw [dif_pos' hin]
      exact hw_ext ⟨i.val, hin⟩
    · rw [dif_neg' hin]
      have hin_eq : i.val = n := by have := i.isLt; omega
      have hfin : (⟨i.val, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.isLt hk) hle⟩ : Fin Nmax) =
          ⟨n, hn_lt⟩ := Fin.ext hin_eq
      rw [hfin]
      exact hceq
  cases hcc : c with
  | c0 => exact restrict_contra N0 hN0.1 hle0 Spec.Color.c0 hN0.2 hcc
  | c1 => exact restrict_contra N1 hN1.1 hle1 Spec.Color.c1 hN1.2 hcc
  | c2 => exact restrict_contra N2 hN2.1 hle2 Spec.Color.c2 hN2.2 hcc
  | c3 => exact restrict_contra N3 hN3.1 hle3 Spec.Color.c3 hN3.2 hcc

noncomputable def konigBranch {m : Spec.Map} (hm : Spec.SimpleMap m) :
    (n : Nat) → { v : Fin n → Spec.Color // Extendable m n v }
  | 0 => ⟨fun i => Fin.elim0 i, extendable_zero hm⟩
  | n + 1 =>
    let prev := konigBranch hm n
    let hex := extendable_step prev.property
    ⟨snocFin prev.val (Classical.choose hex), Classical.choose_spec hex⟩

theorem konigBranch_prefix_add {m : Spec.Map} (hm : Spec.SimpleMap m) (n : Nat) :
    ∀ (d : Nat) (i : Fin n),
      (konigBranch hm (n + d)).val ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n d)⟩ =
        (konigBranch hm n).val i
  | 0, i => rfl
  | d + 1, i => by
    have ih := konigBranch_prefix_add hm n d i
    change snocFin (konigBranch hm (n + d)).val _
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n (d + 1))⟩ =
      (konigBranch hm n).val i
    dsimp only [snocFin]
    have hlt : i.val < n + d := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n d)
    rw [dif_pos' hlt]
    exact ih

theorem konigBranch_prefix_le {m : Spec.Map} (hm : Spec.SimpleMap m)
    {n N : Nat} (hle : n ≤ N) (i : Fin n) :
    (konigBranch hm N).val ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ = (konigBranch hm n).val i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact konigBranch_prefix_add hm n d i

theorem extendable_self_valid {m : Spec.Map} {N : Nat} {v : Fin N → Spec.Color}
    (hv : Extendable m N v) : ValidPrefix m N v := by
  obtain ⟨w, hval, hweq⟩ := hv N (Nat.le_refl N)
  have hwv : w = v := funext fun i => hweq i
  subst hwv
  exact hval

theorem konig_four_coloring {m : Spec.Map} (hm : Spec.SimpleMap m) :
    ∃ φ : Nat → Spec.Color, ∀ N : Nat, ValidPrefix m N (fun i => φ i.val) := by
  let φ : Nat → Spec.Color := fun k => (konigBranch hm (k + 1)).val ⟨k, Nat.lt_succ_self k⟩
  refine ⟨φ, fun N => ?_⟩
  have hmatch : (fun i : Fin N => φ i.val) = (konigBranch hm N).val := by
    funext i
    exact (konigBranch_prefix_le hm i.isLt ⟨i.val, Nat.lt_succ_self i.val⟩).symm
  rw [hmatch]
  exact extendable_self_valid (konigBranch hm N).property

/-! ## 4. Lifting `φ : Nat → Spec.Color` to `Spec.ColorableWith 4 m` -/

noncomputable def limitColorMap (m : Spec.Map) (φ : Nat → Spec.Color) : Spec.Map :=
  fun z1 z2 => ∃ i j : Nat, m (rep i) z1 ∧ m (rep j) z2 ∧ φ i = φ j

theorem four_color_real_plane (m : Spec.Map) (h : Spec.SimpleMap m) :
    Spec.ColorableWith 4 m := by
  obtain ⟨φ, hφ⟩ := konig_four_coloring h
  let k := limitColorMap m φ
  refine ⟨k, { symm := ?_, trans := ?_, sub_domain := ?_, covers := ?_, proper_adj := ?_ }, ?_⟩
  · rintro z1 z2 ⟨i, j, hi, hj, hij⟩
    exact ⟨j, i, hj, hi, hij.symm⟩
  · rintro z1 z2 z3 ⟨i, j1, hi, hj1, he1⟩ ⟨j2, l, hj2, hl, he2⟩
    have hm12 : m (rep j1) (rep j2) := h.trans (rep j1) z2 (rep j2) hj1 (h.symm _ _ hj2)
    let N := max j1 j2 + 1
    have hj12_eq : φ j1 = φ j2 :=
      (hφ N ⟨j1, Nat.lt_succ_of_le (Nat.le_max_left j1 j2)⟩
        ⟨j2, Nat.lt_succ_of_le (Nat.le_max_right j1 j2)⟩).1 hm12
    exact ⟨i, l, hi, hl, he1.trans (hj12_eq.trans he2)⟩
  · rintro z ⟨i, _, hi, _, _⟩
    exact h.trans z (rep i) z (h.symm _ _ hi) hi
  · intro z w hzw
    have hzin : Spec.inMap m z := h.trans z w z hzw (h.symm z w hzw)
    obtain ⟨i, hi⟩ := rep_hits_inMap h hzin
    exact ⟨i, i, hi, h.trans (rep i) z w hi hzw, rfl⟩
  · rintro z1 z2 ⟨i, j, hi, hj, heq⟩ hadj
    have hadj_rep : Spec.Adjacent m (rep i) (rep j) :=
      adjacent_of_rep h.toPlainMap hi hj hadj
    have hii : Spec.inMap m (rep i) := h.trans (rep i) z1 (rep i) hi (h.symm _ _ hi)
    have hjj : Spec.inMap m (rep j) := h.trans (rep j) z2 (rep j) hj (h.symm _ _ hj)
    let N := max i j + 1
    have hmij : m (rep i) (rep j) := by
      apply Classical.byContradiction
      intro hne
      exact (hφ N ⟨i, Nat.lt_succ_of_le (Nat.le_max_left i j)⟩
        ⟨j, Nat.lt_succ_of_le (Nat.le_max_right i j)⟩).2 hii hjj hadj_rep hne heq
    exact h.trans z1 (rep i) z2 (h.symm _ _ hi) (h.trans (rep i) (rep j) z2 hmij hj)
  · letI := Classical.propDecidable
    let dummy : Spec.Point := (Real.ofRat Rat.zero, Real.ofRat Rat.zero)
    let f : Nat → Spec.Point := fun c =>
      let col := natToColor c
      if hex : ∃ i : Nat, Spec.inMap m (rep i) ∧ φ i = col then rep (Classical.choose hex) else dummy
    refine ⟨f, fun z hz => ?_⟩
    rcases hz with ⟨i, _, hi, _, _⟩
    have hii : Spec.inMap m (rep i) := h.trans (rep i) z (rep i) hi (h.symm _ _ hi)
    let c := colorToNat (φ i)
    have hc_lt : c < 4 := colorToNat_lt (φ i)
    have hc_col : natToColor c = φ i := natToColor_colorToNat (φ i)
    have hex : ∃ j : Nat, Spec.inMap m (rep j) ∧ φ j = natToColor c := ⟨i, hii, hc_col.symm⟩
    let j := Classical.choose hex
    have hj_spec := Classical.choose_spec hex
    have hfval : f c = rep j := by
      dsimp only [f]
      exact dif_pos' hex
    refine ⟨c, hc_lt, ?_⟩
    rw [hfval]
    exact ⟨j, i, hj_spec.1, hi, hj_spec.2.trans hc_col⟩

end RealPlane
