import Mathlib

open PowerSeries

-- Formal cosh series: cosh y = Σ_{m≥0} y^{2m}/(2m)!  (eq:source).
noncomputable def coshSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then 1 / (n.factorial : ℚ) else 0

-- Formal integral ∫_0^x f(t) dt.
noncomputable def integ (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else PowerSeries.coeff (n - 1) f / (n : ℚ)

-- eq:source: C(x) = cosh(∫_0^x C(t)^4 dt).
def IsSol (C : PowerSeries ℚ) : Prop :=
  C = PowerSeries.subst (integ (C ^ 4)) coshSeries

-- a(n) = (2n)! [x^{2n}] C(x).
noncomputable def aSeq (C : PowerSeries ℚ) (n : ℕ) : ℚ :=
  ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) C

-- "N divides the rational number q" in the integer sense: q = N z with z ∈ ℤ.
def DvdQ (N : ℤ) (q : ℚ) : Prop := ∃ z : ℤ, q = (N : ℚ) * z

-- cor:threshold: μ(N) = min{m ≥ 0 : N ∣ m!}.
noncomputable def mu (N : ℕ) : ℕ := sInf {m : ℕ | N ∣ m.factorial}

-- Corollary (cor:threshold).  ⌈μ(N)/2⌉ is written (μ(N)+1)/2 in ℕ.
def wishpool_target_prop : Prop :=
  (∃ C : PowerSeries ℚ, IsSol C) ∧
  ∀ C : PowerSeries ℚ, IsSol C →
    (∀ N : ℕ, 1 ≤ N → Nat.Coprime N 6 →
      ∀ n : ℕ, (mu N + 1) / 2 ≤ n → DvdQ (N : ℤ) (aSeq C n)) ∧
    IsLeast {m : ℕ | ∀ n : ℕ, m ≤ n → DvdQ 385 (aSeq C n)} 6
