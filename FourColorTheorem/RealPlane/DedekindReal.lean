module

public import Spec

@[expose] public section

/-!
# Dedekind Reals and Dyadic Rationals over `Spec` (`DedekindReal.lean`)

Provides order-theoretic foundations for `Spec.Rat`, `Spec.Real` (Dedekind lower cuts),
dyadic rationals `k / 2^s`, the Least Upper Bound property (`real_has_sup`), `Real.min`/`Real.max`,
and a surjective countable enumeration of `ℚ × ℚ` (`rep : Nat → Spec.Point`) using only Lean 4's prelude.
-/

namespace RealPlane

open Spec

/-! ## 1. Canonical Rationals `Spec.Rat` -/

theorem rat_ext {p q : Spec.Rat} (hn : p.num = q.num) (hd : p.den = q.den) : p = q := by
  cases p
  cases q
  cases hn
  cases hd
  rfl

theorem rat_ext_iff {p q : Spec.Rat} : p = q ↔ p.num = q.num ∧ p.den = q.den :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨hn, hd⟩ => rat_ext hn hd⟩

instance : DecidableEq Spec.Rat := fun p q =>
  if hn : p.num = q.num then
    if hd : p.den = q.den then isTrue (rat_ext hn hd)
    else isFalse (fun h => hd (rat_ext_iff.mp h).2)
  else isFalse (fun h => hn (rat_ext_iff.mp h).1)

instance : LT Spec.Rat := ⟨Spec.Rat.lt⟩

def Rat.le (p q : Spec.Rat) : Prop :=
  p.num * Int.ofNat q.den ≤ q.num * Int.ofNat p.den

instance : LE Spec.Rat := ⟨Rat.le⟩

instance : DecidableRel Spec.Rat.lt := fun p q =>
  inferInstanceAs (Decidable (p.num * Int.ofNat q.den < q.num * Int.ofNat p.den))

instance : DecidableRel Rat.le := fun p q =>
  inferInstanceAs (Decidable (p.num * Int.ofNat q.den ≤ q.num * Int.ofNat p.den))

theorem rat_lt_irrefl (p : Spec.Rat) : ¬ Spec.Rat.lt p p := by
  unfold Spec.Rat.lt
  omega

theorem rat_lt_trans {p q r : Spec.Rat}
    (hpq : Spec.Rat.lt p q) (hqr : Spec.Rat.lt q r) : Spec.Rat.lt p r := by
  unfold Spec.Rat.lt at hpq hqr ⊢
  have hqden : (0 : Int) < Int.ofNat q.den := Int.natCast_pos.mpr q.den_pos
  have hpden : (0 : Int) < Int.ofNat p.den := Int.natCast_pos.mpr p.den_pos
  have hrden : (0 : Int) < Int.ofNat r.den := Int.natCast_pos.mpr r.den_pos
  have h1 : p.num * Int.ofNat q.den * Int.ofNat r.den < q.num * Int.ofNat p.den * Int.ofNat r.den :=
    Int.mul_lt_mul_of_pos_right hpq hrden
  have h2 : q.num * Int.ofNat r.den * Int.ofNat p.den < r.num * Int.ofNat q.den * Int.ofNat p.den :=
    Int.mul_lt_mul_of_pos_right hqr hpden
  have h12 : p.num * Int.ofNat q.den * Int.ofNat r.den < r.num * Int.ofNat q.den * Int.ofNat p.den := by
    have ha : q.num * Int.ofNat p.den * Int.ofNat r.den = q.num * Int.ofNat r.den * Int.ofNat p.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den) (Int.ofNat r.den), ← Int.mul_assoc]
    omega
  have h3 : (p.num * Int.ofNat r.den) * Int.ofNat q.den < (r.num * Int.ofNat p.den) * Int.ofNat q.den := by
    have hl : (p.num * Int.ofNat r.den) * Int.ofNat q.den = p.num * Int.ofNat q.den * Int.ofNat r.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat r.den) (Int.ofNat q.den), ← Int.mul_assoc]
    have hr : (r.num * Int.ofNat p.den) * Int.ofNat q.den = r.num * Int.ofNat q.den * Int.ofNat p.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den) (Int.ofNat q.den), ← Int.mul_assoc]
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hqden)

theorem rat_lt_asymm {p q : Spec.Rat} (h : Spec.Rat.lt p q) : ¬ Spec.Rat.lt q p := by
  unfold Spec.Rat.lt at h ⊢
  omega

theorem rat_eq_of_cross {p q : Spec.Rat}
    (h : p.num * Int.ofNat q.den = q.num * Int.ofNat p.den) : p = q := by
  have hpden : 0 < p.den := p.den_pos
  have hqden : 0 < q.den := q.den_pos
  have hnat : p.num.natAbs * q.den = q.num.natAbs * p.den := by
    have ha := congrArg Int.natAbs h
    simp only [Int.natAbs_mul] at ha
    exact ha
  have hpdvd : p.den ∣ q.den := by
    have hc : Nat.Coprime p.den p.num.natAbs := by
      change Nat.gcd p.den p.num.natAbs = 1
      rw [Nat.gcd_comm]
      exact p.reduced
    have hdvd : p.den ∣ q.den * p.num.natAbs :=
      ⟨q.num.natAbs, by
        have h1 : q.den * p.num.natAbs = p.num.natAbs * q.den := Nat.mul_comm _ _
        have h2 : q.num.natAbs * p.den = p.den * q.num.natAbs := Nat.mul_comm _ _
        calc q.den * p.num.natAbs = p.num.natAbs * q.den := h1
          _ = q.num.natAbs * p.den := hnat
          _ = p.den * q.num.natAbs := h2⟩
    exact hc.dvd_of_dvd_mul_right hdvd
  have hqdvd : q.den ∣ p.den := by
    have hc : Nat.Coprime q.den q.num.natAbs := by
      change Nat.gcd q.den q.num.natAbs = 1
      rw [Nat.gcd_comm]
      exact q.reduced
    have hdvd : q.den ∣ p.den * q.num.natAbs :=
      ⟨p.num.natAbs, by
        have h1 : p.den * q.num.natAbs = q.num.natAbs * p.den := Nat.mul_comm _ _
        have h2 : p.num.natAbs * q.den = q.den * p.num.natAbs := Nat.mul_comm _ _
        calc p.den * q.num.natAbs = q.num.natAbs * p.den := h1
          _ = p.num.natAbs * q.den := hnat.symm
          _ = q.den * p.num.natAbs := h2⟩
    exact hc.dvd_of_dvd_mul_right hdvd
  have hdeq : p.den = q.den := Nat.dvd_antisymm hpdvd hqdvd
  have hnum : p.num = q.num := by
    rw [hdeq] at h
    have hpos : (0 : Int) < Int.ofNat q.den := Int.natCast_pos.mpr hqden
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hpos) h
  exact rat_ext hnum hdeq

theorem rat_lt_trichotomy (p q : Spec.Rat) :
    Spec.Rat.lt p q ∨ p = q ∨ Spec.Rat.lt q p := by
  unfold Spec.Rat.lt
  have h : p.num * Int.ofNat q.den < q.num * Int.ofNat p.den ∨
           p.num * Int.ofNat q.den = q.num * Int.ofNat p.den ∨
           q.num * Int.ofNat p.den < p.num * Int.ofNat q.den := by omega
  rcases h with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl (rat_eq_of_cross heq))
  · exact Or.inr (Or.inr hgt)

theorem rat_le_iff_not_lt {p q : Spec.Rat} : Rat.le p q ↔ ¬ Spec.Rat.lt q p := by
  unfold Rat.le Spec.Rat.lt
  omega

theorem rat_lt_or_ge (p q : Spec.Rat) : Spec.Rat.lt p q ∨ Rat.le q p := by
  unfold Spec.Rat.lt Rat.le
  omega

theorem rat_le_refl (p : Spec.Rat) : Rat.le p p := by
  unfold Rat.le
  omega

theorem rat_le_of_lt {p q : Spec.Rat} (h : Spec.Rat.lt p q) : Rat.le p q := by
  unfold Spec.Rat.lt Rat.le at *
  omega

theorem rat_le_trans {p q r : Spec.Rat} (hpq : Rat.le p q) (hqr : Rat.le q r) : Rat.le p r := by
  rw [rat_le_iff_not_lt] at hpq hqr ⊢
  intro hrp
  rcases rat_lt_trichotomy p q with hpq' | rfl | hqp'
  · exact hqr (rat_lt_trans hrp hpq')
  · exact hqr hrp
  · exact hpq hqp'

theorem rat_lt_of_lt_of_le {p q r : Spec.Rat}
    (hpq : Spec.Rat.lt p q) (hqr : Rat.le q r) : Spec.Rat.lt p r := by
  rcases rat_lt_trichotomy q r with h | rfl | h
  · exact rat_lt_trans hpq h
  · exact hpq
  · exact absurd h (rat_le_iff_not_lt.mp hqr)

theorem rat_lt_of_le_of_lt {p q r : Spec.Rat}
    (hpq : Rat.le p q) (hqr : Spec.Rat.lt q r) : Spec.Rat.lt p r := by
  rcases rat_lt_trichotomy p q with h | rfl | h
  · exact rat_lt_trans h hqr
  · exact hqr
  · exact absurd h (rat_le_iff_not_lt.mp hpq)

/-- Smart constructor normalizing `n / d` with `0 < d`. -/
def Rat.mkNorm (n : Int) (d : Nat) (hd : 0 < d) : Spec.Rat :=
  let g := Nat.gcd n.natAbs d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hgd : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hgn : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have hgn_int : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr hgn
  { num := n / (g : Int)
    den := d / g
    den_pos := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
    reduced := by
      have hdiv : (n / (g : Int)).natAbs = n.natAbs / g := by
        rw [Int.natAbs_ediv, Int.natAbs_natCast]
        have h : 0 ≤ n ∨ (g : Int) = 0 ∨ (g : Int) ∣ n := Or.inr (Or.inr hgn_int)
        simp only [h, ↓reduceIte, Nat.add_zero]
      rw [hdiv, Nat.gcd_div hgn hgd, Nat.div_self hg] }

theorem rat_mkNorm_cross (n : Int) (d : Nat) (hd : 0 < d) :
    (Rat.mkNorm n d hd).num * Int.ofNat d = n * Int.ofNat (Rat.mkNorm n d hd).den := by
  let g := Nat.gcd n.natAbs d
  have hgd : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hgn_int : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left n.natAbs d)
  have hnum : (Rat.mkNorm n d hd).num * (g : Int) = n := Int.ediv_mul_cancel hgn_int
  have hden : (Rat.mkNorm n d hd).den * g = d := Nat.div_mul_cancel hgd
  have hden_int : Int.ofNat (Rat.mkNorm n d hd).den * (g : Int) = Int.ofNat d := by
    have hmul := Int.natCast_mul (Rat.mkNorm n d hd).den g
    change Int.ofNat ((Rat.mkNorm n d hd).den * g) = Int.ofNat (Rat.mkNorm n d hd).den * (g : Int) at hmul
    rw [hden] at hmul
    exact hmul.symm
  calc (Rat.mkNorm n d hd).num * Int.ofNat d
      = (Rat.mkNorm n d hd).num * (Int.ofNat (Rat.mkNorm n d hd).den * (g : Int)) := by rw [← hden_int]
    _ = ((Rat.mkNorm n d hd).num * (g : Int)) * Int.ofNat (Rat.mkNorm n d hd).den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (Rat.mkNorm n d hd).den) (g : Int), ← Int.mul_assoc]
    _ = n * Int.ofNat (Rat.mkNorm n d hd).den := by rw [hnum]

theorem rat_lt_mkNorm_iff (p : Spec.Rat) (n : Int) (d : Nat) (hd : 0 < d) :
    Spec.Rat.lt p (Rat.mkNorm n d hd) ↔ p.num * Int.ofNat d < n * Int.ofNat p.den := by
  unfold Spec.Rat.lt
  let q := Rat.mkNorm n d hd
  have hq : 0 < q.den := q.den_pos
  have hd_pos : (0 : Int) < Int.ofNat d := Int.natCast_pos.mpr hd
  have hq_pos : (0 : Int) < Int.ofNat q.den := Int.natCast_pos.mpr hq
  have hcross : q.num * Int.ofNat d = n * Int.ofNat q.den := rat_mkNorm_cross n d hd
  constructor
  · intro h
    have hmul : p.num * Int.ofNat q.den * Int.ofNat d < q.num * Int.ofNat p.den * Int.ofNat d :=
      Int.mul_lt_mul_of_pos_right h hd_pos
    have hr : q.num * Int.ofNat p.den * Int.ofNat d = n * Int.ofNat p.den * Int.ofNat q.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den) (Int.ofNat d), ← Int.mul_assoc, hcross,
          Int.mul_assoc, Int.mul_comm (Int.ofNat q.den) (Int.ofNat p.den), ← Int.mul_assoc]
    have hl : p.num * Int.ofNat d * Int.ofNat q.den = p.num * Int.ofNat q.den * Int.ofNat d := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat d) (Int.ofNat q.den), ← Int.mul_assoc]
    rw [hr, ← hl] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hq_pos)
  · intro h
    have hmul : p.num * Int.ofNat d * Int.ofNat q.den < n * Int.ofNat p.den * Int.ofNat q.den :=
      Int.mul_lt_mul_of_pos_right h hq_pos
    have hr : n * Int.ofNat p.den * Int.ofNat q.den = q.num * Int.ofNat p.den * Int.ofNat d := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den) (Int.ofNat q.den), ← Int.mul_assoc, ← hcross,
          Int.mul_assoc, Int.mul_comm (Int.ofNat d) (Int.ofNat p.den), ← Int.mul_assoc]
    have hl : p.num * Int.ofNat q.den * Int.ofNat d = p.num * Int.ofNat d * Int.ofNat q.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den) (Int.ofNat d), ← Int.mul_assoc]
    rw [hr, ← hl] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hd_pos)

theorem rat_mkNorm_lt_iff (n : Int) (d : Nat) (hd : 0 < d) (q : Spec.Rat) :
    Spec.Rat.lt (Rat.mkNorm n d hd) q ↔ n * Int.ofNat q.den < q.num * Int.ofNat d := by
  unfold Spec.Rat.lt
  let p := Rat.mkNorm n d hd
  have hp_pos : (0 : Int) < Int.ofNat p.den := Int.natCast_pos.mpr p.den_pos
  have hd_pos : (0 : Int) < Int.ofNat d := Int.natCast_pos.mpr hd
  have hcross : p.num * Int.ofNat d = n * Int.ofNat p.den := rat_mkNorm_cross n d hd
  constructor
  · intro h
    have hmul : p.num * Int.ofNat q.den * Int.ofNat d < q.num * Int.ofNat p.den * Int.ofNat d :=
      Int.mul_lt_mul_of_pos_right h hd_pos
    have hl : p.num * Int.ofNat q.den * Int.ofNat d = n * Int.ofNat q.den * Int.ofNat p.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den) (Int.ofNat d), ← Int.mul_assoc, hcross,
          Int.mul_assoc, Int.mul_comm (Int.ofNat p.den) (Int.ofNat q.den), ← Int.mul_assoc]
    have hr : q.num * Int.ofNat d * Int.ofNat p.den = q.num * Int.ofNat p.den * Int.ofNat d := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat d) (Int.ofNat p.den), ← Int.mul_assoc]
    rw [hl, ← hr] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hp_pos)
  · intro h
    have hmul : n * Int.ofNat q.den * Int.ofNat p.den < q.num * Int.ofNat d * Int.ofNat p.den :=
      Int.mul_lt_mul_of_pos_right h hp_pos
    have hl : n * Int.ofNat q.den * Int.ofNat p.den = p.num * Int.ofNat q.den * Int.ofNat d := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den) (Int.ofNat p.den), ← Int.mul_assoc, ← hcross,
          Int.mul_assoc, Int.mul_comm (Int.ofNat d) (Int.ofNat q.den), ← Int.mul_assoc]
    have hr : q.num * Int.ofNat p.den * Int.ofNat d = q.num * Int.ofNat d * Int.ofNat p.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den) (Int.ofNat d), ← Int.mul_assoc]
    rw [hl, ← hr] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hd_pos)

theorem rat_mkNorm_lt_mkNorm_iff (n1 n2 : Int) {d1 d2 : Nat} (h1 : 0 < d1) (h2 : 0 < d2) :
    Spec.Rat.lt (Rat.mkNorm n1 d1 h1) (Rat.mkNorm n2 d2 h2) ↔
      n1 * Int.ofNat d2 < n2 * Int.ofNat d1 := by
  let p := Rat.mkNorm n1 d1 h1
  let q := Rat.mkNorm n2 d2 h2
  have hp_pos : (0 : Int) < Int.ofNat p.den := Int.natCast_pos.mpr p.den_pos
  have hq_pos : (0 : Int) < Int.ofNat q.den := Int.natCast_pos.mpr q.den_pos
  have hd1 : (0 : Int) < Int.ofNat d1 := Int.natCast_pos.mpr h1
  have hd2 : (0 : Int) < Int.ofNat d2 := Int.natCast_pos.mpr h2
  have c1 : p.num * Int.ofNat d1 = n1 * Int.ofNat p.den := rat_mkNorm_cross n1 d1 h1
  have c2 : q.num * Int.ofNat d2 = n2 * Int.ofNat q.den := rat_mkNorm_cross n2 d2 h2
  change p.num * Int.ofNat q.den < q.num * Int.ofNat p.den ↔ _
  constructor
  · intro h
    have hmul1 : p.num * Int.ofNat q.den * Int.ofNat d1 * Int.ofNat d2 <
                 q.num * Int.ofNat p.den * Int.ofNat d1 * Int.ofNat d2 :=
      Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_right h hd1) hd2
    have hl : p.num * Int.ofNat q.den * Int.ofNat d1 * Int.ofNat d2 =
        n1 * Int.ofNat d2 * (Int.ofNat p.den * Int.ofNat q.den) := by
      calc p.num * Int.ofNat q.den * Int.ofNat d1 * Int.ofNat d2
          = (p.num * Int.ofNat d1) * Int.ofNat q.den * Int.ofNat d2 := by
              rw [Int.mul_assoc p.num, Int.mul_comm (Int.ofNat q.den) (Int.ofNat d1), ← Int.mul_assoc]
        _ = n1 * Int.ofNat p.den * Int.ofNat q.den * Int.ofNat d2 := by rw [c1]
        _ = n1 * Int.ofNat d2 * (Int.ofNat p.den * Int.ofNat q.den) := by
              rw [Int.mul_assoc n1 (Int.ofNat p.den) (Int.ofNat q.den),
                  Int.mul_assoc n1 (Int.ofNat p.den * Int.ofNat q.den) (Int.ofNat d2),
                  Int.mul_comm (Int.ofNat p.den * Int.ofNat q.den) (Int.ofNat d2),
                  ← Int.mul_assoc n1]
    have hr : q.num * Int.ofNat p.den * Int.ofNat d1 * Int.ofNat d2 =
        n2 * Int.ofNat d1 * (Int.ofNat p.den * Int.ofNat q.den) := by
      calc q.num * Int.ofNat p.den * Int.ofNat d1 * Int.ofNat d2
          = (q.num * Int.ofNat d2) * Int.ofNat p.den * Int.ofNat d1 := by
              rw [Int.mul_assoc (q.num * Int.ofNat p.den), Int.mul_comm (Int.ofNat d1) (Int.ofNat d2),
                  ← Int.mul_assoc (q.num * Int.ofNat p.den),
                  Int.mul_assoc q.num (Int.ofNat p.den) (Int.ofNat d2),
                  Int.mul_comm (Int.ofNat p.den) (Int.ofNat d2), ← Int.mul_assoc q.num]
        _ = n2 * Int.ofNat q.den * Int.ofNat p.den * Int.ofNat d1 := by rw [c2]
        _ = n2 * Int.ofNat d1 * (Int.ofNat p.den * Int.ofNat q.den) := by
              rw [Int.mul_assoc n2 (Int.ofNat q.den) (Int.ofNat p.den),
                  Int.mul_comm (Int.ofNat q.den) (Int.ofNat p.den),
                  Int.mul_assoc n2 _ (Int.ofNat d1),
                  Int.mul_comm _ (Int.ofNat d1), ← Int.mul_assoc n2]
    rw [hl, hr] at hmul1
    exact Int.lt_of_mul_lt_mul_right hmul1 (Int.le_of_lt (Int.mul_pos hp_pos hq_pos))
  · intro h
    have hmul : n1 * Int.ofNat d2 * Int.ofNat p.den * Int.ofNat q.den <
                n2 * Int.ofNat d1 * Int.ofNat p.den * Int.ofNat q.den :=
      Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_right h hp_pos) hq_pos
    have hl : n1 * Int.ofNat d2 * Int.ofNat p.den * Int.ofNat q.den =
        p.num * Int.ofNat q.den * (Int.ofNat d1 * Int.ofNat d2) := by
      calc n1 * Int.ofNat d2 * Int.ofNat p.den * Int.ofNat q.den
          = (n1 * Int.ofNat p.den) * Int.ofNat d2 * Int.ofNat q.den := by
              rw [Int.mul_assoc n1, Int.mul_comm (Int.ofNat d2) (Int.ofNat p.den), ← Int.mul_assoc]
        _ = p.num * Int.ofNat d1 * Int.ofNat d2 * Int.ofNat q.den := by rw [c1]
        _ = p.num * Int.ofNat q.den * (Int.ofNat d1 * Int.ofNat d2) := by
              rw [Int.mul_assoc p.num (Int.ofNat d1) (Int.ofNat d2),
                  Int.mul_assoc p.num _ (Int.ofNat q.den),
                  Int.mul_comm _ (Int.ofNat q.den), ← Int.mul_assoc p.num]
    have hr : n2 * Int.ofNat d1 * Int.ofNat p.den * Int.ofNat q.den =
        q.num * Int.ofNat p.den * (Int.ofNat d1 * Int.ofNat d2) := by
      calc n2 * Int.ofNat d1 * Int.ofNat p.den * Int.ofNat q.den
          = (n2 * Int.ofNat q.den) * Int.ofNat d1 * Int.ofNat p.den := by
              rw [Int.mul_assoc (n2 * Int.ofNat d1), Int.mul_comm (Int.ofNat p.den) (Int.ofNat q.den),
                  ← Int.mul_assoc (n2 * Int.ofNat d1),
                  Int.mul_assoc n2 (Int.ofNat d1) (Int.ofNat q.den),
                  Int.mul_comm (Int.ofNat d1) (Int.ofNat q.den), ← Int.mul_assoc n2]
        _ = q.num * Int.ofNat d2 * Int.ofNat d1 * Int.ofNat p.den := by rw [c2]
        _ = q.num * Int.ofNat p.den * (Int.ofNat d1 * Int.ofNat d2) := by
              rw [Int.mul_assoc q.num (Int.ofNat d2) (Int.ofNat d1),
                  Int.mul_comm (Int.ofNat d2) (Int.ofNat d1),
                  Int.mul_assoc q.num _ (Int.ofNat p.den),
                  Int.mul_comm _ (Int.ofNat p.den), ← Int.mul_assoc q.num]
    rw [hl, hr] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt (Int.mul_pos hd1 hd2))

theorem rat_mkNorm_eq_mkNorm_iff (n1 n2 : Int) {d1 d2 : Nat} (h1 : 0 < d1) (h2 : 0 < d2) :
    Rat.mkNorm n1 d1 h1 = Rat.mkNorm n2 d2 h2 ↔ n1 * Int.ofNat d2 = n2 * Int.ofNat d1 := by
  constructor
  · intro h
    have c1 := rat_mkNorm_cross n1 d1 h1
    have c2 := rat_mkNorm_cross n2 d2 h2
    rw [h] at c1
    have hq_pos : (0 : Int) < Int.ofNat (Rat.mkNorm n2 d2 h2).den :=
      Int.natCast_pos.mpr (Rat.mkNorm n2 d2 h2).den_pos
    have hprod : n1 * Int.ofNat d2 * Int.ofNat (Rat.mkNorm n2 d2 h2).den =
        n2 * Int.ofNat d1 * Int.ofNat (Rat.mkNorm n2 d2 h2).den := by
      calc n1 * Int.ofNat d2 * Int.ofNat (Rat.mkNorm n2 d2 h2).den
          = (n1 * Int.ofNat (Rat.mkNorm n2 d2 h2).den) * Int.ofNat d2 := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat d2), ← Int.mul_assoc]
        _ = ((Rat.mkNorm n2 d2 h2).num * Int.ofNat d1) * Int.ofNat d2 := by rw [← c1]
        _ = ((Rat.mkNorm n2 d2 h2).num * Int.ofNat d2) * Int.ofNat d1 := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat d1), ← Int.mul_assoc]
        _ = (n2 * Int.ofNat (Rat.mkNorm n2 d2 h2).den) * Int.ofNat d1 := by rw [c2]
        _ = n2 * Int.ofNat d1 * Int.ofNat (Rat.mkNorm n2 d2 h2).den := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (Rat.mkNorm n2 d2 h2).den), ← Int.mul_assoc]
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hq_pos) hprod
  · intro h
    rcases rat_lt_trichotomy (Rat.mkNorm n1 d1 h1) (Rat.mkNorm n2 d2 h2) with hlt | heq | hgt
    · have := (rat_mkNorm_lt_mkNorm_iff n1 n2 h1 h2).mp hlt
      exact absurd h (by omega)
    · exact heq
    · have := (rat_mkNorm_lt_mkNorm_iff n2 n1 h2 h1).mp hgt
      exact absurd h (by omega)

def Rat.ofInt (n : Int) : Spec.Rat :=
  { num := n, den := 1, den_pos := Nat.zero_lt_one, reduced := Nat.gcd_one_right _ }

def Rat.zero : Spec.Rat := Rat.ofInt 0
def Rat.one : Spec.Rat := Rat.ofInt 1

instance : Inhabited Spec.Rat := ⟨Rat.zero⟩

def Rat.add (p q : Spec.Rat) : Spec.Rat :=
  Rat.mkNorm (p.num * Int.ofNat q.den + q.num * Int.ofNat p.den) (p.den * q.den)
    (Nat.mul_pos p.den_pos q.den_pos)

def Rat.neg (p : Spec.Rat) : Spec.Rat :=
  { num := -p.num
    den := p.den
    den_pos := p.den_pos
    reduced := by simpa [Int.natAbs_neg] using p.reduced }

def Rat.sub (p q : Spec.Rat) : Spec.Rat := Rat.add p (Rat.neg q)

def Rat.midpoint (p q : Spec.Rat) : Spec.Rat :=
  Rat.mkNorm (p.num * Int.ofNat q.den + q.num * Int.ofNat p.den) (2 * (p.den * q.den))
    (Nat.mul_pos (by decide) (Nat.mul_pos p.den_pos q.den_pos))

theorem rat_lt_midpoint_left {p q : Spec.Rat} (h : Spec.Rat.lt p q) :
    Spec.Rat.lt p (Rat.midpoint p q) := by
  unfold Spec.Rat.lt at h
  unfold Rat.midpoint
  rw [rat_lt_mkNorm_iff]
  have hpden : (0 : Int) < Int.ofNat p.den := Int.natCast_pos.mpr p.den_pos
  have hmul : p.num * Int.ofNat q.den * Int.ofNat p.den < q.num * Int.ofNat p.den * Int.ofNat p.den :=
    Int.mul_lt_mul_of_pos_right h hpden
  change p.num * Int.ofNat (2 * (p.den * q.den)) < _
  have hden : Int.ofNat (2 * (p.den * q.den)) = 2 * (Int.ofNat p.den * Int.ofNat q.den) := by
    change ((2 * (p.den * q.den) : Nat) : Int) = 2 * ((p.den : Int) * (q.den : Int))
    rw [Int.natCast_mul, Int.natCast_mul]; rfl
  rw [hden]
  have hcomm : p.num * (2 * (Int.ofNat p.den * Int.ofNat q.den)) =
      2 * (p.num * Int.ofNat q.den * Int.ofNat p.den) := by
    calc p.num * (2 * (Int.ofNat p.den * Int.ofNat q.den))
        = (p.num * 2) * (Int.ofNat p.den * Int.ofNat q.den) := by rw [Int.mul_assoc]
      _ = (2 * p.num) * (Int.ofNat q.den * Int.ofNat p.den) := by rw [Int.mul_comm p.num 2, Int.mul_comm (Int.ofNat p.den)]
      _ = 2 * (p.num * (Int.ofNat q.den * Int.ofNat p.den)) := by rw [Int.mul_assoc]
      _ = 2 * (p.num * Int.ofNat q.den * Int.ofNat p.den) := by rw [Int.mul_assoc p.num]
  have hr : (p.num * Int.ofNat q.den + q.num * Int.ofNat p.den) * Int.ofNat p.den =
      p.num * Int.ofNat q.den * Int.ofNat p.den + q.num * Int.ofNat p.den * Int.ofNat p.den :=
    Int.add_mul _ _ _
  omega

theorem rat_midpoint_lt_right {p q : Spec.Rat} (h : Spec.Rat.lt p q) :
    Spec.Rat.lt (Rat.midpoint p q) q := by
  unfold Spec.Rat.lt at h
  unfold Rat.midpoint
  rw [rat_mkNorm_lt_iff]
  have hqden : (0 : Int) < Int.ofNat q.den := Int.natCast_pos.mpr q.den_pos
  have hmul : p.num * Int.ofNat q.den * Int.ofNat q.den < q.num * Int.ofNat p.den * Int.ofNat q.den :=
    Int.mul_lt_mul_of_pos_right h hqden
  change _ < q.num * Int.ofNat (2 * (p.den * q.den))
  have hden : Int.ofNat (2 * (p.den * q.den)) = 2 * (Int.ofNat p.den * Int.ofNat q.den) := by
    change ((2 * (p.den * q.den) : Nat) : Int) = 2 * ((p.den : Int) * (q.den : Int))
    rw [Int.natCast_mul, Int.natCast_mul]; rfl
  rw [hden]
  have hcomm : q.num * (2 * (Int.ofNat p.den * Int.ofNat q.den)) =
      2 * (q.num * Int.ofNat p.den * Int.ofNat q.den) := by
    calc q.num * (2 * (Int.ofNat p.den * Int.ofNat q.den))
        = (q.num * 2) * (Int.ofNat p.den * Int.ofNat q.den) := by rw [Int.mul_assoc]
      _ = (2 * q.num) * (Int.ofNat p.den * Int.ofNat q.den) := by rw [Int.mul_comm q.num 2]
      _ = 2 * (q.num * (Int.ofNat p.den * Int.ofNat q.den)) := by rw [Int.mul_assoc]
      _ = 2 * (q.num * Int.ofNat p.den * Int.ofNat q.den) := by rw [Int.mul_assoc q.num]
  have hl : (p.num * Int.ofNat q.den + q.num * Int.ofNat p.den) * Int.ofNat q.den =
      p.num * Int.ofNat q.den * Int.ofNat q.den + q.num * Int.ofNat p.den * Int.ofNat q.den :=
    Int.add_mul _ _ _
  omega

theorem rat_exists_lt (p : Spec.Rat) : ∃ r : Spec.Rat, Spec.Rat.lt r p := by
  refine ⟨Rat.mkNorm (p.num - 1) p.den p.den_pos, ?_⟩
  rw [rat_mkNorm_lt_iff]
  have hp : (0 : Int) < Int.ofNat p.den := Int.natCast_pos.mpr p.den_pos
  exact Int.mul_lt_mul_of_pos_right (by omega) hp

theorem rat_exists_gt (p : Spec.Rat) : ∃ r : Spec.Rat, Spec.Rat.lt p r := by
  refine ⟨Rat.mkNorm (p.num + 1) p.den p.den_pos, ?_⟩
  rw [rat_lt_mkNorm_iff]
  have hp : (0 : Int) < Int.ofNat p.den := Int.natCast_pos.mpr p.den_pos
  exact Int.mul_lt_mul_of_pos_right (by omega) hp

/-- Dyadic rational `k / 2^s`. -/
def dyadic (k : Int) (s : Nat) : Spec.Rat :=
  Rat.mkNorm k (2 ^ s) (Nat.pow_pos (by decide))

theorem dyadic_lt_iff (k1 k2 : Int) (s1 s2 : Nat) :
    Spec.Rat.lt (dyadic k1 s1) (dyadic k2 s2) ↔
      k1 * Int.ofNat (2 ^ s2) < k2 * Int.ofNat (2 ^ s1) :=
  rat_mkNorm_lt_mkNorm_iff k1 k2 (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem dyadic_lt_iff_same (k1 k2 : Int) (s : Nat) :
    Spec.Rat.lt (dyadic k1 s) (dyadic k2 s) ↔ k1 < k2 := by
  rw [dyadic_lt_iff]
  have hs : (0 : Int) < Int.ofNat (2 ^ s) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  constructor
  · intro h; exact Int.lt_of_mul_lt_mul_right h (Int.le_of_lt hs)
  · intro h; exact Int.mul_lt_mul_of_pos_right h hs

theorem dyadic_eq_shift (k : Int) (s d : Nat) :
    dyadic k s = dyadic (k * Int.ofNat (2 ^ d)) (s + d) := by
  unfold dyadic
  rw [rat_mkNorm_eq_mkNorm_iff]
  have hpow : (2 : Nat) ^ (s + d) = 2 ^ s * 2 ^ d := Nat.pow_add 2 s d
  have hpow_int : Int.ofNat (2 ^ (s + d)) = Int.ofNat (2 ^ s) * Int.ofNat (2 ^ d) := by
    have hc := congrArg Int.ofNat hpow
    change ((2 ^ (s + d) : Nat) : Int) = ((2 ^ s * 2 ^ d : Nat) : Int) at hc
    rwa [Int.natCast_mul] at hc
  rw [hpow_int, Int.mul_assoc, Int.mul_comm (Int.ofNat (2 ^ d)) (Int.ofNat (2 ^ s))]

theorem lt_pow_two_self (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem exists_dyadic_between {p q : Spec.Rat} (hpq : Spec.Rat.lt p q) :
    ∃ k : Int, ∃ s : Nat, Spec.Rat.lt p (dyadic k s) ∧ Spec.Rat.lt (dyadic k s) q := by
  unfold Spec.Rat.lt at hpq
  let s := p.den * q.den
  have hpow : p.den * q.den < 2 ^ s := lt_pow_two_self s
  have hpden_pos : (0 : Int) < Int.ofNat p.den := Int.natCast_pos.mpr p.den_pos
  have hqden_pos : (0 : Int) < Int.ofNat q.den := Int.natCast_pos.mpr q.den_pos
  have hgap : (1 : Int) ≤ q.num * Int.ofNat p.den - p.num * Int.ofNat q.den := by omega
  have hpow_int : Int.ofNat p.den * Int.ofNat q.den < Int.ofNat (2 ^ s) := by
    have h1 : ((p.den * q.den : Nat) : Int) < ((2 ^ s : Nat) : Int) := Int.ofNat_lt.mpr hpow
    rwa [Int.natCast_mul] at h1
  let numScaled : Int := p.num * Int.ofNat (2 ^ s)
  let k : Int := numScaled / Int.ofNat p.den + 1
  have hk_low : numScaled < k * Int.ofNat p.den := by
    have hdiv := Int.mul_ediv_add_emod numScaled (Int.ofNat p.den)
    have hrem : numScaled % Int.ofNat p.den < Int.ofNat p.den :=
      Int.emod_lt_of_pos numScaled hpden_pos
    have h1 : k * Int.ofNat p.den = (numScaled / Int.ofNat p.den) * Int.ofNat p.den + Int.ofNat p.den := by
      dsimp [k]; rw [Int.add_mul, Int.one_mul]
    rw [Int.mul_comm (Int.ofNat p.den)] at hdiv
    omega
  have hk_hi : k * Int.ofNat p.den ≤ numScaled + Int.ofNat p.den := by
    have hdiv := Int.ediv_mul_add_emod numScaled (Int.ofNat p.den)
    have hrem0 : 0 ≤ numScaled % Int.ofNat p.den :=
      Int.emod_nonneg numScaled (Int.ne_of_gt hpden_pos)
    have h1 : k * Int.ofNat p.den = (numScaled / Int.ofNat p.den) * Int.ofNat p.den + Int.ofNat p.den := by
      dsimp [k]; rw [Int.add_mul, Int.one_mul]
    omega
  refine ⟨k, s, ?_, ?_⟩
  · unfold dyadic
    rw [rat_lt_mkNorm_iff]
    exact hk_low
  · unfold dyadic
    rw [rat_mkNorm_lt_iff]
    have h1 : k * Int.ofNat p.den * Int.ofNat q.den ≤ (numScaled + Int.ofNat p.den) * Int.ofNat q.den :=
      Int.mul_le_mul_of_nonneg_right hk_hi (Int.le_of_lt hqden_pos)
    have h2 : (numScaled + Int.ofNat p.den) * Int.ofNat q.den =
        p.num * Int.ofNat q.den * Int.ofNat (2 ^ s) + Int.ofNat p.den * Int.ofNat q.den := by
      dsimp [numScaled]
      rw [Int.add_mul, Int.mul_right_comm p.num]
    have h3 : (1 : Int) * Int.ofNat (2 ^ s) ≤ (q.num * Int.ofNat p.den - p.num * Int.ofNat q.den) * Int.ofNat (2 ^ s) :=
      Int.mul_le_mul_of_nonneg_right hgap (Int.natCast_nonneg _)
    have hl : k * Int.ofNat q.den * Int.ofNat p.den = k * Int.ofNat p.den * Int.ofNat q.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den) (Int.ofNat p.den), ← Int.mul_assoc]
    have hr : q.num * Int.ofNat (2 ^ s) * Int.ofNat p.den = q.num * Int.ofNat p.den * Int.ofNat (2 ^ s) := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (2 ^ s)) (Int.ofNat p.den), ← Int.mul_assoc]
    have hsub : q.num * Int.ofNat p.den * Int.ofNat (2 ^ s) - p.num * Int.ofNat q.den * Int.ofNat (2 ^ s) =
        (q.num * Int.ofNat p.den - p.num * Int.ofNat q.den) * Int.ofNat (2 ^ s) := by
      rw [Int.sub_mul]
    have h4 : k * Int.ofNat q.den * Int.ofNat p.den < q.num * Int.ofNat (2 ^ s) * Int.ofNat p.den := by
      omega
    exact Int.lt_of_mul_lt_mul_right h4 (Int.le_of_lt hpden_pos)

/-! ## 2. Dedekind Reals `Spec.Real` -/

theorem real_ext {x y : Spec.Real} (h : ∀ q : Spec.Rat, x.cut q ↔ y.cut q) : x = y := by
  have hcut : x.cut = y.cut := funext fun q => propext (h q)
  cases x
  cases y
  cases hcut
  rfl

def Real.le (x y : Spec.Real) : Prop := ∀ q : Spec.Rat, x.cut q → y.cut q

instance : LT Spec.Real := ⟨Spec.Real.lt⟩
instance : LE Spec.Real := ⟨Real.le⟩

theorem real_lt_irrefl (x : Spec.Real) : ¬ Spec.Real.lt x x := by
  rintro ⟨q, h1, h2⟩
  exact h2 h1

theorem real_lt_trans {x y z : Spec.Real}
    (hxy : Spec.Real.lt x y) (hyz : Spec.Real.lt y z) : Spec.Real.lt x z := by
  rcases hxy with ⟨q, hqy, hqx⟩
  rcases hyz with ⟨r, hrz, hry⟩
  rcases rat_lt_trichotomy q r with hqr | rfl | hrq
  · refine ⟨r, hrz, ?_⟩
    intro hrx
    exact hqx (x.lower r q hqr hrx)
  · exact absurd hqy hry
  · exact absurd (y.lower q r hrq hqy) hry

theorem real_lt_asymm {x y : Spec.Real} (h : Spec.Real.lt x y) : ¬ Spec.Real.lt y x :=
  fun h2 => real_lt_irrefl x (real_lt_trans h h2)

theorem real_le_iff_not_lt {x y : Spec.Real} : Real.le x y ↔ ¬ Spec.Real.lt y x := by
  constructor
  · intro hle ⟨q, hqx, hqy⟩
    exact hqy (hle q hqx)
  · intro hnlt q hqx
    exact Classical.byContradiction fun hqy => hnlt ⟨q, hqx, hqy⟩

theorem real_lt_trichotomy (x y : Spec.Real) :
    Spec.Real.lt x y ∨ x = y ∨ Spec.Real.lt y x := by
  by_cases hxy : Spec.Real.lt x y
  · exact Or.inl hxy
  · by_cases hyx : Spec.Real.lt y x
    · exact Or.inr (Or.inr hyx)
    · refine Or.inr (Or.inl (real_ext fun q => ⟨?_, ?_⟩))
      · exact (real_le_iff_not_lt.mpr hyx) q
      · exact (real_le_iff_not_lt.mpr hxy) q

theorem real_le_refl (x : Spec.Real) : Real.le x x := fun _ h => h

theorem real_le_trans {x y z : Spec.Real} (hxy : Real.le x y) (hyz : Real.le y z) : Real.le x z :=
  fun q hx => hyz q (hxy q hx)

theorem real_le_antisymm {x y : Spec.Real} (hxy : Real.le x y) (hyx : Real.le y x) : x = y :=
  real_ext fun q => ⟨hxy q, hyx q⟩

theorem real_le_total (x y : Spec.Real) : Real.le x y ∨ Real.le y x := by
  rw [real_le_iff_not_lt, real_le_iff_not_lt]
  by_cases h : Spec.Real.lt y x
  · exact Or.inr (real_lt_asymm h)
  · exact Or.inl h

theorem real_lt_or_ge (x y : Spec.Real) : Spec.Real.lt x y ∨ Real.le y x := by
  rw [real_le_iff_not_lt]
  exact Classical.em _

theorem real_le_of_lt {x y : Spec.Real} (h : Spec.Real.lt x y) : Real.le x y :=
  real_le_iff_not_lt.mpr (real_lt_asymm h)

theorem real_lt_of_le_of_lt {x y z : Spec.Real}
    (hxy : Real.le x y) (hyz : Spec.Real.lt y z) : Spec.Real.lt x z := by
  rcases hyz with ⟨q, hqz, hqy⟩
  exact ⟨q, hqz, fun hqx => hqy (hxy q hqx)⟩

theorem real_lt_of_lt_of_le {x y z : Spec.Real}
    (hxy : Spec.Real.lt x y) (hyz : Real.le y z) : Spec.Real.lt x z := by
  rcases hxy with ⟨q, hqy, hqx⟩
  exact ⟨q, hyz q hqy, hqx⟩

def Real.ofRat (r : Spec.Rat) : Spec.Real where
  cut := fun q => Spec.Rat.lt q r
  nonempty := rat_exists_lt r
  bounded := ⟨r, fun _ h => h⟩
  lower := fun _ _ h1 h2 => rat_lt_trans h1 h2
  isOpen := fun q hq => ⟨Rat.midpoint q r, rat_lt_midpoint_left hq, rat_midpoint_lt_right hq⟩

instance : Inhabited Spec.Real := ⟨Real.ofRat Rat.zero⟩

theorem ofRat_lt_real_iff (q : Spec.Rat) (x : Spec.Real) :
    Spec.Real.lt (Real.ofRat q) x ↔ x.cut q := by
  constructor
  · rintro ⟨r, hrx, hrq⟩
    rcases rat_lt_trichotomy q r with hqr | rfl | hrq'
    · exact x.lower r q hqr hrx
    · exact hrx
    · exact absurd hrq' hrq
  · intro hxq
    rcases x.isOpen q hxq with ⟨r, hqr, hrx⟩
    exact ⟨r, hrx, fun hrq => rat_lt_asymm hqr hrq⟩

theorem real_lt_ofRat_iff (x : Spec.Real) (q : Spec.Rat) :
    Spec.Real.lt x (Real.ofRat q) ↔ ∃ r : Spec.Rat, Spec.Rat.lt r q ∧ ¬ x.cut r :=
  Iff.rfl

theorem ofRat_lt_iff (p q : Spec.Rat) :
    Spec.Real.lt (Real.ofRat p) (Real.ofRat q) ↔ Spec.Rat.lt p q := by
  rw [ofRat_lt_real_iff]
  rfl

theorem ofRat_le_iff (p q : Spec.Rat) :
    Real.le (Real.ofRat p) (Real.ofRat q) ↔ Rat.le p q := by
  rw [real_le_iff_not_lt, ofRat_lt_iff, rat_le_iff_not_lt]

theorem ofRat_inj {p q : Spec.Rat} (h : Real.ofRat p = Real.ofRat q) : p = q := by
  rcases rat_lt_trichotomy p q with hpq | rfl | hqp
  · exact absurd ((ofRat_lt_iff p q).mpr hpq) (h ▸ real_lt_irrefl _)
  · rfl
  · exact absurd ((ofRat_lt_iff q p).mpr hqp) (h ▸ real_lt_irrefl _)

theorem real_exists_lt (x : Spec.Real) : ∃ y : Spec.Real, Spec.Real.lt y x := by
  rcases x.nonempty with ⟨q, hq⟩
  exact ⟨Real.ofRat q, (ofRat_lt_real_iff q x).mpr hq⟩

theorem real_exists_gt (x : Spec.Real) : ∃ y : Spec.Real, Spec.Real.lt x y := by
  rcases x.bounded with ⟨u, hu⟩
  rcases rat_exists_gt u with ⟨v, huv⟩
  refine ⟨Real.ofRat v, u, huv, ?_⟩
  intro hxu
  exact rat_lt_irrefl u (hu u hxu)

theorem exists_rat_between {x y : Spec.Real} (hxy : Spec.Real.lt x y) :
    ∃ q : Spec.Rat, Spec.Real.lt x (Real.ofRat q) ∧ Spec.Real.lt (Real.ofRat q) y := by
  rcases hxy with ⟨q1, hqy1, hqx1⟩
  rcases y.isOpen q1 hqy1 with ⟨q2, hq12, hqy2⟩
  refine ⟨q2, ⟨q1, hq12, hqx1⟩, (ofRat_lt_real_iff q2 y).mpr hqy2⟩

theorem exists_dyadic_between_real {x y : Spec.Real} (hxy : Spec.Real.lt x y) :
    ∃ k : Int, ∃ s : Nat, Spec.Real.lt x (Real.ofRat (dyadic k s)) ∧
      Spec.Real.lt (Real.ofRat (dyadic k s)) y := by
  rcases exists_rat_between hxy with ⟨q1, hxq1, hq1y⟩
  rcases exists_rat_between hq1y with ⟨q2, hq12, hq2y⟩
  rw [ofRat_lt_iff] at hq12
  rcases exists_dyadic_between hq12 with ⟨k, s, hk1, hk2⟩
  refine ⟨k, s, real_lt_trans hxq1 ((ofRat_lt_iff q1 (dyadic k s)).mpr hk1),
    real_lt_trans ((ofRat_lt_iff (dyadic k s) q2).mpr hk2) hq2y⟩

def Real.min (x y : Spec.Real) : Spec.Real where
  cut := fun q => x.cut q ∧ y.cut q
  nonempty := by
    rcases x.nonempty with ⟨a, ha⟩
    rcases y.nonempty with ⟨b, hb⟩
    rcases rat_lt_trichotomy a b with hab | rfl | hba
    · exact ⟨a, ha, y.lower b a hab hb⟩
    · exact ⟨a, ha, hb⟩
    · exact ⟨b, x.lower a b hba ha, hb⟩
  bounded := by
    rcases x.bounded with ⟨u, hu⟩
    exact ⟨u, fun q hq => hu q hq.1⟩
  lower := fun q r hrq ⟨hqx, hqy⟩ => ⟨x.lower q r hrq hqx, y.lower q r hrq hqy⟩
  isOpen := fun q ⟨hqx, hqy⟩ => by
    rcases x.isOpen q hqx with ⟨r1, hqr1, hr1x⟩
    rcases y.isOpen q hqy with ⟨r2, hqr2, hr2y⟩
    rcases rat_lt_trichotomy r1 r2 with h12 | rfl | h21
    · exact ⟨r1, hqr1, hr1x, y.lower r2 r1 h12 hr2y⟩
    · exact ⟨r1, hqr1, hr1x, hr2y⟩
    · exact ⟨r2, hqr2, x.lower r1 r2 h21 hr1x, hr2y⟩

theorem real_min_le_left (x y : Spec.Real) : Real.le (Real.min x y) x := fun _ h => h.1
theorem real_min_le_right (x y : Spec.Real) : Real.le (Real.min x y) y := fun _ h => h.2

theorem real_lt_min {z x y : Spec.Real}
    (hx : Spec.Real.lt z x) (hy : Spec.Real.lt z y) : Spec.Real.lt z (Real.min x y) := by
  rcases hx with ⟨a, hax, haz⟩
  rcases hy with ⟨b, hby, hbz⟩
  rcases rat_lt_trichotomy a b with hab | rfl | hba
  · exact ⟨a, ⟨hax, y.lower b a hab hby⟩, haz⟩
  · exact ⟨a, ⟨hax, hby⟩, haz⟩
  · exact ⟨b, ⟨x.lower a b hba hax, hby⟩, hbz⟩

def Real.max (x y : Spec.Real) : Spec.Real where
  cut := fun q => x.cut q ∨ y.cut q
  nonempty := by
    rcases x.nonempty with ⟨q, hq⟩
    exact ⟨q, Or.inl hq⟩
  bounded := by
    rcases x.bounded with ⟨u1, hu1⟩
    rcases y.bounded with ⟨u2, hu2⟩
    rcases rat_lt_trichotomy u1 u2 with h12 | rfl | h21
    · exact ⟨u2, fun q hq => hq.elim (fun hx => rat_lt_trans (hu1 q hx) h12) (hu2 q)⟩
    · exact ⟨u1, fun q hq => hq.elim (hu1 q) (hu2 q)⟩
    · exact ⟨u1, fun q hq => hq.elim (hu1 q) (fun hy => rat_lt_trans (hu2 q hy) h21)⟩
  lower := fun q r hrq hq => hq.elim (fun hx => Or.inl (x.lower q r hrq hx)) (fun hy => Or.inr (y.lower q r hrq hy))
  isOpen := fun q hq => hq.elim
    (fun hx => by rcases x.isOpen q hx with ⟨r, hr, hrx⟩; exact ⟨r, hr, Or.inl hrx⟩)
    (fun hy => by rcases y.isOpen q hy with ⟨r, hr, hry⟩; exact ⟨r, hr, Or.inr hry⟩)

theorem real_le_max_left (x y : Spec.Real) : Real.le x (Real.max x y) := fun _ h => Or.inl h
theorem real_le_max_right (x y : Spec.Real) : Real.le y (Real.max x y) := fun _ h => Or.inr h

theorem real_max_lt {x y z : Spec.Real}
    (hx : Spec.Real.lt x z) (hy : Spec.Real.lt y z) : Spec.Real.lt (Real.max x y) z := by
  rcases hx with ⟨a, haz, hax⟩
  rcases hy with ⟨b, hbz, hby⟩
  rcases rat_lt_trichotomy a b with hab | rfl | hba
  · exact ⟨b, hbz, fun h => h.elim (fun ha => hax (x.lower b a hab ha)) hby⟩
  · exact ⟨a, haz, fun h => h.elim hax hby⟩
  · exact ⟨a, haz, fun h => h.elim hax (fun hb => hby (y.lower a b hba hb))⟩

/-- Dedekind completeness (Least Upper Bound property) of `Spec.Real`. -/
def realSup (S : Spec.Real → Prop) (hne : ∃ x, S x) (hbdd : ∃ u, ∀ x, S x → Real.le x u) :
    Spec.Real where
  cut := fun q => ∃ x, S x ∧ x.cut q
  nonempty := by
    rcases hne with ⟨x, hx⟩
    rcases x.nonempty with ⟨q, hq⟩
    exact ⟨q, x, hx, hq⟩
  bounded := by
    rcases hbdd with ⟨u, hu⟩
    rcases u.bounded with ⟨b, hb⟩
    exact ⟨b, fun q ⟨x, hx, hqx⟩ => hb q (hu x hx q hqx)⟩
  lower := fun q r hrq ⟨x, hx, hqx⟩ => ⟨x, hx, x.lower q r hrq hqx⟩
  isOpen := fun q ⟨x, hx, hqx⟩ => by
    rcases x.isOpen q hqx with ⟨r, hr, hrx⟩
    exact ⟨r, hr, x, hx, hrx⟩

theorem real_has_sup (S : Spec.Real → Prop) (hne : ∃ x, S x)
    (hbdd : ∃ u, ∀ x, S x → Real.le x u) :
    ∃ s : Spec.Real, (∀ x, S x → Real.le x s) ∧ (∀ u, (∀ x, S x → Real.le x u) → Real.le s u) := by
  refine ⟨realSup S hne hbdd, ?_, ?_⟩
  · intro x hx q hqx
    exact ⟨x, hx, hqx⟩
  · intro u hu q ⟨x, hx, hqx⟩
    exact hu x hx q hqx

/-! ## 3. Countable Enumeration of `ℚ × ℚ` (`rep : Nat → Spec.Point`) -/

def natToInt (n : Nat) : Int :=
  if n % 2 = 0 then Int.ofNat (n / 2) else -Int.ofNat (n / 2 + 1)

def intToNat (z : Int) : Nat :=
  match z with
  | Int.ofNat k => 2 * k
  | Int.negSucc k => 2 * k + 1

theorem natToInt_intToNat (z : Int) : natToInt (intToNat z) = z := by
  cases z with
  | ofNat k =>
    unfold intToNat natToInt
    have hmod : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simp only [hmod, ↓reduceIte, hdiv]
  | negSucc k =>
    unfold intToNat natToInt
    have hmod : ¬ (2 * k + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    rfl

def pairNat (a b : Nat) : Nat :=
  ((a + b) * (a + b + 1)) / 2 + b

theorem pairNat_ge_fst (a b : Nat) : a ≤ pairNat a b := by
  unfold pairNat
  have h1 : 2 * a ≤ (a + b) * (a + b + 1) := by
    have ha : a ≤ a + b := Nat.le_add_right a b
    have h2 : 2 ≤ a + b + 1 ∨ a + b = 0 := by omega
    rcases h2 with hge | h0
    · calc 2 * a ≤ 2 * (a + b) := Nat.mul_le_mul_left 2 ha
        _ ≤ (a + b + 1) * (a + b) := Nat.mul_le_mul_right _ hge
        _ = (a + b) * (a + b + 1) := Nat.mul_comm _ _
    · have : a = 0 := by omega
      omega
  omega

theorem pairNat_ge_snd (a b : Nat) : b ≤ pairNat a b := by
  unfold pairNat
  omega

def unpairStep (n a : Nat) : Option Nat :=
  (List.range (n + 1)).find? (fun b => decide (pairNat a b = n))

def unpair (n : Nat) : Nat × Nat :=
  match (List.range (n + 1)).find? (fun a => (unpairStep n a).isSome) with
  | none => (0, 0)
  | some a =>
    match unpairStep n a with
    | none => (a, 0)
    | some b => (a, b)

theorem two_dvd_mul_succ (n : Nat) : 2 ∣ n * (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨m + k + 1, ?_⟩
    have hstep : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      have h1 : (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
      rw [h1, Nat.mul_comm k (k + 1), Nat.mul_comm (k + 1) 2]
    rw [hstep, hm]
    omega

theorem pairNat_lt_of_sum_lt {a1 b1 a2 b2 : Nat} (h : a1 + b1 < a2 + b2) :
    pairNat a1 b1 < pairNat a2 b2 := by
  unfold pairNat
  have he1 : 2 ∣ (a1 + b1) * (a1 + b1 + 1) := two_dvd_mul_succ (a1 + b1)
  have he2 : 2 ∣ (a2 + b2) * (a2 + b2 + 1) := two_dvd_mul_succ (a2 + b2)
  have htri : (a1 + b1 + 1) * (a1 + b1 + 2) ≤ (a2 + b2) * (a2 + b2 + 1) :=
    Nat.mul_le_mul h (by omega)
  have hstep1 : (a1 + b1) * (a1 + b1 + 1) + 2 * (a1 + b1 + 1) =
      (a1 + b1 + 1) * (a1 + b1 + 2) := by
    rw [Nat.mul_comm (a1 + b1) (a1 + b1 + 1), Nat.mul_comm 2 (a1 + b1 + 1), ← Nat.mul_add]
  omega

theorem pairNat_inj_left {a1 b1 a2 b2 : Nat} (h : pairNat a1 b1 = pairNat a2 b2) :
    a1 + b1 = a2 + b2 := by
  rcases Nat.lt_trichotomy (a1 + b1) (a2 + b2) with hlt | heq | hgt
  · exact False.elim (Nat.ne_of_lt (pairNat_lt_of_sum_lt hlt) h)
  · exact heq
  · exact False.elim (Nat.ne_of_gt (pairNat_lt_of_sum_lt hgt) h)

theorem pairNat_inj {a1 b1 a2 b2 : Nat} (h : pairNat a1 b1 = pairNat a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hs := pairNat_inj_left h
  unfold pairNat at h
  rw [hs] at h
  have hb : b1 = b2 := by omega
  omega

theorem unpair_pairNat (a b : Nat) : unpair (pairNat a b) = (a, b) := by
  let n := pairNat a b
  have ha_mem : a ∈ List.range (n + 1) := List.mem_range.mpr (Nat.lt_succ_of_le (pairNat_ge_fst a b))
  have hb_mem : b ∈ List.range (n + 1) := List.mem_range.mpr (Nat.lt_succ_of_le (pairNat_ge_snd a b))
  have hstep_a : ∃ b', unpairStep n a = some b' := by
    have hne : unpairStep n a ≠ none := by
      intro hnone
      have hp := List.find?_eq_none.mp hnone b hb_mem
      simp [n] at hp
    cases h : unpairStep n a with
    | none => exact absurd h hne
    | some b' => exact ⟨b', rfl⟩
  have hsome_isSome : (unpairStep n a).isSome = true := by
    rcases hstep_a with ⟨b', hb'⟩
    simp [hb']
  have hfind : ∃ a', (List.range (n + 1)).find? (fun x => (unpairStep n x).isSome) = some a' := by
    have hne : (List.range (n + 1)).find? (fun x => (unpairStep n x).isSome) ≠ none := by
      intro hnone
      have hp := List.find?_eq_none.mp hnone a ha_mem
      simp [hsome_isSome] at hp
    cases h : (List.range (n + 1)).find? (fun x => (unpairStep n x).isSome) with
    | none => exact absurd h hne
    | some a' => exact ⟨a', rfl⟩
  rcases hfind with ⟨a', ha'⟩
  have his : (unpairStep n a').isSome = true :=
    List.find?_some (p := fun x => (unpairStep n x).isSome) ha'
  cases hsb : unpairStep n a' with
  | none => simp [hsb] at his
  | some b' =>
    have hpred := List.find?_some (p := fun b => decide (pairNat a' b = n)) hsb
    have heq : pairNat a' b' = pairNat a b := by simpa [n] using hpred
    have ⟨ea, eb⟩ := pairNat_inj heq
    unfold unpair
    rw [ha']
    dsimp
    rw [hsb, ea, eb]

def enumRat (n : Nat) : Spec.Rat :=
  let (i, j) := unpair n
  Rat.mkNorm (natToInt i) (j + 1) (Nat.succ_pos j)

theorem enumRat_surjective (r : Spec.Rat) : ∃ n : Nat, enumRat n = r := by
  let i := intToNat r.num
  let j := r.den - 1
  refine ⟨pairNat i j, ?_⟩
  unfold enumRat
  rw [unpair_pairNat]
  have hj : j + 1 = r.den := Nat.sub_add_cancel r.den_pos
  have hi : natToInt i = r.num := natToInt_intToNat r.num
  dsimp
  rw [hi]
  apply rat_eq_of_cross
  let r' := Rat.mkNorm r.num (j + 1) (Nat.succ_pos j)
  have hc : r'.num * Int.ofNat (j + 1) = r.num * Int.ofNat r'.den :=
    rat_mkNorm_cross r.num (j + 1) (Nat.succ_pos j)
  have hmul : r'.num * Int.ofNat r.den = r'.num * Int.ofNat (j + 1) := by
    rw [hj]
  exact hmul.trans hc

def enumRatPair (n : Nat) : Spec.Rat × Spec.Rat :=
  let (nx, ny) := unpair n
  (enumRat nx, enumRat ny)

theorem enumRatPair_surjective (qx qy : Spec.Rat) : ∃ n : Nat, enumRatPair n = (qx, qy) := by
  rcases enumRat_surjective qx with ⟨nx, hnx⟩
  rcases enumRat_surjective qy with ⟨ny, hny⟩
  refine ⟨pairNat nx ny, ?_⟩
  unfold enumRatPair
  rw [unpair_pairNat]
  dsimp
  rw [hnx, hny]

/-- Canonical countable dense sequence in `ℝ²` (`ℚ × ℚ`). -/
def rep (n : Nat) : Spec.Point :=
  let (qx, qy) := enumRatPair n
  (Real.ofRat qx, Real.ofRat qy)

theorem exists_rep_in_openRect (x1 x2 y1 y2 : Spec.Real)
    (hx : Spec.Real.lt x1 x2) (hy : Spec.Real.lt y1 y2) :
    ∃ n : Nat, Spec.OpenRect x1 x2 y1 y2 (rep n) := by
  rcases exists_rat_between hx with ⟨qx, hqx1, hqx2⟩
  rcases exists_rat_between hy with ⟨qy, hqy1, hqy2⟩
  rcases enumRatPair_surjective qx qy with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  change Spec.Real.lt x1 (rep n).1 ∧ Spec.Real.lt (rep n).1 x2 ∧
         Spec.Real.lt y1 (rep n).2 ∧ Spec.Real.lt (rep n).2 y2
  have hrep : rep n = (Real.ofRat qx, Real.ofRat qy) := by
    unfold rep
    rw [hn]
  rw [hrep]
  exact ⟨hqx1, hqx2, hqy1, hqy2⟩

end RealPlane
