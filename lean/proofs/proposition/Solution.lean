import Target

open PowerSeries

lemma seven_integ_zero (f : PowerSeries ℚ) : constantCoeff (integ f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, integ, coeff_mk, ite_eq_left rfl]

lemma seven_integ_deriv (f : PowerSeries ℚ) : derivative (integ f) = f := by
  ext n
  rw [coeff_derivative, integ, coeff_mk, ite_eq_right (Nat.succ_ne_zero n),
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (by positivity)]

lemma seven_cosh_zero : constantCoeff coshSeries = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coshSeries, coeff_mk]
  norm_num

lemma seven_sub_zero {g : PowerSeries ℚ} (hg : constantCoeff g = 0)
    (f : PowerSeries ℚ) : constantCoeff (subst g f) = constantCoeff f :=
  constantCoeff_subst_of_constantCoeff_zero (a := g) hg f

lemma seven_sub_one {g : PowerSeries ℚ} (hg : HasSubst g) :
    subst g (1 : PowerSeries ℚ) = 1 := by
  rw [← coe_substAlgHom hg, map_one]

lemma seven_exists : ∃ f : PowerSeries ℚ, IsSol f := by
  let p := integ ((coshSeries ^ 4)⁻¹)
  have hp : constantCoeff p = 0 := seven_integ_zero _
  have hc : coeff 1 p = 1 := by
    simp [p, integ, constantCoeff_inv, seven_cosh_zero]
  have hu : IsUnit (coeff 1 p) := hc.symm ▸ isUnit_one
  let g := p.substInvOfIsUnit hu
  have hg : constantCoeff g = 0 := constantCoeff_substInvOfIsUnit _ _
  have hs := HasSubst.of_constantCoeff_zero' hg
  have hpg : subst g p = X := subst_substInvOfIsUnit_right p hp hu
  have hd : subst g ((coshSeries ^ 4)⁻¹) * derivative g = 1 := by
    have he := congrArg (derivative (R := ℚ)) hpg
    rw [derivative_subst hs, derivative_X] at he
    simpa only [p, seven_integ_deriv] using he
  let f : PowerSeries ℚ := subst g coshSeries
  have hi : f ^ 4 * subst g ((coshSeries ^ 4)⁻¹) = 1 := by
    unfold f
    rw [← subst_pow hs, ← subst_mul hs, PowerSeries.mul_inv_cancel _ (by
      simp [seven_cosh_zero]), seven_sub_one hs]
  have ht : integ (f ^ 4) = g := by
    apply derivative.ext
    · rw [seven_integ_deriv]
      calc
        f ^ 4 = f ^ 4 * 1 := (mul_one _).symm
        _ = _ := by rw [← hd, ← mul_assoc, hi, one_mul]
    · rw [seven_integ_zero, hg]
  exact ⟨f, by unfold IsSol; rw [ht]⟩

lemma seven_cosh_d0 : constantCoeff (derivative coshSeries) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, coshSeries, coeff_mk]
  norm_num

lemma seven_cosh_dd : derivative (derivative coshSeries) = coshSeries := by
  ext n
  rw [coeff_derivative, coeff_derivative, coshSeries, coeff_mk, coeff_mk,
    Nat.factorial_succ, Nat.factorial_succ]
  simp only [Nat.even_add_one, not_not, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  split
  · have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · ring

structure SevenFlow (f s : PowerSeries ℚ) : Prop where
  f0 : constantCoeff f = 1
  s0 : constantCoeff s = 0
  df : derivative f = s * f ^ 4
  ds : derivative s = f ^ 5

lemma seven_flow {f : PowerSeries ℚ} (hf : IsSol f) : ∃ s, SevenFlow f s := by
  let g := integ (f ^ 4)
  have hg : constantCoeff g = 0 := seven_integ_zero _
  have hd : derivative g = f ^ 4 := seven_integ_deriv _
  have hs := HasSubst.of_constantCoeff_zero' hg
  change f = subst g coshSeries at hf
  refine ⟨subst g (derivative coshSeries), ?_, ?_, ?_, ?_⟩
  · exact (congrArg constantCoeff hf).trans ((seven_sub_zero hg _).trans seven_cosh_zero)
  · exact (seven_sub_zero hg _).trans seven_cosh_d0
  · conv_lhs => rw [hf, derivative_subst hs, hd]
  · rw [derivative_subst hs, seven_cosh_dd, hd, ← hf, pow_succ f 4, mul_comm]

lemma SevenFlow.invariant {f s : PowerSeries ℚ} (h : SevenFlow f s) :
    f ^ 2 - s ^ 2 = 1 := by
  apply derivative.ext
  · rw [map_sub, derivative_pow, derivative_pow, derivative_one, h.df, h.ds]
    norm_num
    ring
  · simp [h.f0, h.s0]

-- Manyama's recurrence for the even derivatives of powers.
lemma SevenFlow.power {f s : PowerSeries ℚ} (h : SevenFlow f s) (k : ℕ) :
    derivative (f ^ k) = k * (s * f ^ (k + 3)) := by
  rw [derivative_pow, h.df]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, show k.succ + 3 = k + 4 from rfl, pow_add]
    ring

lemma SevenFlow.twice {f s : PowerSeries ℚ} (h : SevenFlow f s) (k : ℕ) :
    derivative (derivative (f ^ k)) =
      (↑(k * (k + 4)) : PowerSeries ℚ) * f ^ (k + 8) -
      (↑(k * (k + 3)) : PowerSeries ℚ) * f ^ (k + 6) := by
  have he : s ^ 2 = f ^ 2 - 1 := by linear_combination -h.invariant
  rw [h.power, Derivation.leibniz, Derivation.map_natCast, Derivation.leibniz,
    h.power, h.ds]
  simp only [smul_eq_mul, mul_zero, add_zero, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, show k + 3 + 3 = k + 6 from rfl, pow_add]
  linear_combination (k : PowerSeries ℚ) * (k + 3) * f ^ k * f ^ 6 * he

def sevenColumn : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k =>
    ↑(k * (k + 4)) * sevenColumn n (k + 8) -
    ↑(k * (k + 3)) * sevenColumn n (k + 6)

noncomputable def sevenE (j : ℕ) (f : PowerSeries ℚ) : ℚ :=
  j.factorial * coeff j f

lemma sevenE_step (j : ℕ) (f : PowerSeries ℚ) :
    sevenE (j + 1) f = sevenE j (derivative f) := by
  simp only [sevenE, Nat.factorial_succ, coeff_derivative, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  ring

lemma SevenFlow.column {f s : PowerSeries ℚ} (h : SevenFlow f s) (n k : ℕ) :
    sevenE (2 * n) (f ^ k) = (sevenColumn n k : ℚ) := by
  induction n generalizing k with
  | zero => simp [sevenE, sevenColumn, h.f0]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sevenE_step, sevenE_step, h.twice,
      sevenColumn, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ← ih, ← ih]
    simp only [sevenE, map_sub, coeff_natCast_mul]
    ring

lemma SevenFlow.a {f s : PowerSeries ℚ} (h : SevenFlow f s) (n : ℕ) :
    aSeq f n = (sevenColumn n 1 : ℚ) := by
  simpa only [pow_one, sevenE, aSeq] using h.column n 1

lemma seven_five : sevenColumn 5 1 = 15335425 := by decide

lemma SevenFlow.cubic {f s : PowerSeries ℚ} (h : SevenFlow f s) :
    ∃ u : PowerSeries ℚ, constantCoeff u = 0 ∧ u * f = s ∧
      3 * u = 3 * X + u ^ 3 := by
  let u := s * f⁻¹
  have hf : constantCoeff f ≠ 0 := by rw [h.f0]; exact one_ne_zero
  have hu : constantCoeff u = 0 := by simp [u, h.s0]
  have he : u * f = s := by
    unfold u
    rw [mul_assoc, PowerSeries.inv_mul_cancel f hf, mul_one]
  have hi : (1 - u ^ 2) * f ^ 2 = 1 := by
    rw [sub_mul, one_mul, ← mul_pow, he, h.invariant]
  have du : derivative u = f ^ 2 := by
    have d := congrArg (derivative (R := ℚ)) he
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h.df, h.ds, ← he] at d
    apply mul_left_cancel₀ (show f ≠ 0 by intro e; apply hf; rw [e, map_zero])
    linear_combination d + f ^ 3 * hi
  refine ⟨u, hu, he, derivative.ext ?_ ?_⟩
  · have h3 : derivative (3 : PowerSeries ℚ) = 0 := by
      simpa using (derivative (R := ℚ)).map_natCast 3
    conv_rhs => rw [map_add, Derivation.leibniz, derivative_X, derivative_pow]
    rw [Derivation.leibniz, h3, du]
    simp only [smul_eq_mul, Nat.cast_ofNat, show 3 - 1 = (2 : ℕ) from rfl]
    linear_combination 3 * hi
  · simp [hu]

-- Rationals with a denominator dividing some power of six.
def sevenDen : Subring ℚ where
  carrier := {q | ∃ (m : ℕ) (z : ℤ), q * 6 ^ m = (z : ℚ)}
  one_mem' := ⟨0, 1, by norm_num⟩
  zero_mem' := ⟨0, 0, by norm_num⟩
  neg_mem' := by
    rintro q ⟨m, z, hz⟩
    exact ⟨m, -z, by rw [neg_mul, hz, Int.cast_neg]⟩
  add_mem' := by
    rintro a b ⟨m, z, hz⟩ ⟨n, w, hw⟩
    refine ⟨m + n, z * 6 ^ n + w * 6 ^ m, ?_⟩
    push_cast
    rw [← hz, ← hw, pow_add]
    ring
  mul_mem' := by
    rintro a b ⟨m, z, hz⟩ ⟨n, w, hw⟩
    refine ⟨m + n, z * w, ?_⟩
    rw [Int.cast_mul, ← hz, ← hw, pow_add]
    ring

lemma seven_product {a b : PowerSeries ℚ} {n : ℕ}
    (ha : ∀ i ≤ n, coeff i a ∈ sevenDen) (hb : ∀ i ≤ n, coeff i b ∈ sevenDen) :
    coeff n (a * b) ∈ sevenDen := by
  rw [coeff_mul]
  apply sevenDen.sum_mem
  rintro ⟨i, j⟩ hij
  have h : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  exact sevenDen.mul_mem (ha i (by omega)) (hb j (by omega))

lemma seven_lower {a b : PowerSeries ℚ} {n : ℕ}
    (a0 : constantCoeff a = 0) (b0 : constantCoeff b = 0)
    (ha : ∀ i < n, coeff i a ∈ sevenDen) (hb : ∀ i < n, coeff i b ∈ sevenDen) :
    coeff n (a * b) ∈ sevenDen := by
  rw [coeff_mul]
  apply sevenDen.sum_mem
  rintro ⟨i, j⟩ hij
  have h : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : i = 0
  · subst i
    simp [a0]
  by_cases hj : j = 0
  · subst j
    simp [b0]
  exact sevenDen.mul_mem (ha i (by omega)) (hb j (by omega))

lemma seven_u {u : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (he : 3 * u = 3 * X + u ^ 3) (n : ℕ) : coeff n u ∈ sevenDen := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp : coeff n (u ^ 3) ∈ sevenDen := by
      rw [pow_succ, sq]
      apply seven_lower (by simp [hu]) hu _ ih
      intro i hi
      exact seven_product (fun j hj => ih j (by omega)) (fun j hj => ih j (by omega))
    have hx : coeff n (X : PowerSeries ℚ) ∈ sevenDen := by
      rw [coeff_X]
      split <;> simp
    have hd : (3 : ℚ)⁻¹ ∈ sevenDen := ⟨1, 2, by norm_num⟩
    have eq := congrArg (coeff n) he
    rw [map_add, coeff_ofNat_mul, coeff_ofNat_mul] at eq
    have e : coeff n u = coeff n X + 3⁻¹ * coeff n (u ^ 3) := by linarith
    rw [e]
    exact sevenDen.add_mem hx (sevenDen.mul_mem hd hp)

lemma SevenFlow.coeffs {f s : PowerSeries ℚ} (h : SevenFlow f s) (n : ℕ) :
    coeff n f ∈ sevenDen := by
  obtain ⟨u, hu, he, hc⟩ := h.cubic
  let v := f - 1
  have hv : constantCoeff v = 0 := by simp [v, h.f0]
  have eq : 2 * v = s * s - v * v := by
    unfold v
    linear_combination h.invariant
  have ho (i : ℕ) : coeff i (1 : PowerSeries ℚ) ∈ sevenDen := by
    rw [coeff_one]
    split <;> simp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hv' (i : ℕ) (hi : i < n) : coeff i v ∈ sevenDen := by
      rw [show v = f - 1 from rfl, map_sub]
      exact sevenDen.sub_mem (ih i hi) (ho i)
    have hs' (i : ℕ) (hi : i < n) : coeff i s ∈ sevenDen := by
      rw [← he]
      exact seven_product (fun j _ => seven_u hu hc j) (fun j hj => ih j (by omega))
    have hs := seven_lower h.s0 h.s0 hs' hs'
    have hp := seven_lower hv hv hv' hv'
    have hd : (2 : ℚ)⁻¹ ∈ sevenDen := ⟨1, 3, by norm_num⟩
    have e := congrArg (coeff n) eq
    rw [coeff_ofNat_mul, map_sub (coeff n) (s * s) (v * v)] at e
    have ev : coeff n v = 2⁻¹ * (coeff n (s * s) - coeff n (v * v)) := by linarith
    have hm : coeff n v ∈ sevenDen := ev.symm ▸ sevenDen.mul_mem hd (sevenDen.sub_mem hs hp)
    have ef : f = v + 1 := (sub_add_cancel f 1).symm
    rw [ef, map_add]
    exact sevenDen.add_mem hm (ho n)

lemma SevenFlow.dvd {f s : PowerSeries ℚ} (h : SevenFlow f s) {N n : ℕ}
    (hc : Nat.Coprime N 6) (hd : N ∣ (2 * n).factorial) : DvdQ (N : ℤ) (aSeq f n) := by
  obtain ⟨m, z, hz⟩ := h.coeffs (2 * n)
  have he : sevenColumn n 1 * (6 : ℤ) ^ m = ((2 * n).factorial : ℤ) * z := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← h.a, aSeq, mul_assoc, hz]
  have h6 : IsCoprime (N : ℤ) 6 := by exact_mod_cast hc.isCoprime
  have hj : (N : ℤ) ∣ ((2 * n).factorial : ℤ) := by exact_mod_cast hd
  have hd' : (N : ℤ) ∣ sevenColumn n 1 := by
    apply (h6.pow_right (n := m)).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_of_dvd_left hj z
  obtain ⟨w, hw⟩ := hd'
  refine ⟨w, ?_⟩
  rw [h.a, hw, Int.cast_mul]

lemma seven_threshold {N n : ℕ} (hn : 1 ≤ N) (ht : (mu N + 1) / 2 ≤ n) :
    N ∣ (2 * n).factorial := by
  have hm : N ∣ (mu N).factorial :=
    Nat.sInf_mem (s := {m : ℕ | N ∣ m.factorial}) ⟨N, Nat.dvd_factorial hn le_rfl⟩
  exact hm.trans (Nat.factorial_dvd_factorial (by omega))

lemma SevenFlow.sharp {f s : PowerSeries ℚ} (h : SevenFlow f s) :
    IsLeast {m : ℕ | ∀ n : ℕ, m ≤ n → DvdQ 385 (aSeq f n)} 6 := by
  constructor
  · intro n hn
    have hd : 385 ∣ Nat.factorial 11 := by decide
    exact h.dvd (N := 385) (by decide) (hd.trans (Nat.factorial_dvd_factorial (by omega)))
  · intro m hm
    by_contra! hlt
    obtain ⟨z, hz⟩ := hm 5 (by omega)
    rw [h.a, seven_five] at hz
    have e : (15335425 : ℤ) = 385 * z := by exact_mod_cast hz
    omega

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨seven_exists, ?_⟩
  intro f hf
  obtain ⟨s, h⟩ := seven_flow hf
  exact ⟨fun _ hn hc _ ht => h.dvd hc (seven_threshold hn ht), h.sharp⟩
