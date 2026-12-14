import Target

open Set Filter Topology

private noncomputable def Bessel.coeff (ν : ℝ) (k : ℕ) : ℝ :=
  1 / ((k.factorial : ℝ) * Real.Gamma (k + ν + 1))

private theorem Bessel.coeff_pos {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    0 < Bessel.coeff ν k := by
  have hn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  exact one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
    (Real.Gamma_pos_of_pos (by linarith)))

private theorem Bessel.coeff_shift (ν : ℝ) (k : ℕ) :
    (k + 1 : ℝ) * Bessel.coeff ν (k + 1) = Bessel.coeff (ν + 1) k := by
  unfold Bessel.coeff
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    show (k : ℝ) + 1 + ν + 1 = (k : ℝ) + (ν + 1) + 1 by ring]
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  rw [mul_assoc]
  simp only [one_div, mul_inv_rev]
  rw [show (k + 1 : ℝ) * _ = ((k + 1 : ℝ) * (k + 1 : ℝ)⁻¹) *
    ((k.factorial : ℝ) * Real.Gamma (k + (ν + 1) + 1))⁻¹ by rw [mul_inv_rev]; ring,
    mul_inv_cancel₀ hk, one_mul, mul_inv_rev]

private theorem Bessel.coeff_order {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    ((k : ℝ) + ν + 1) * Bessel.coeff (ν + 1) k = Bessel.coeff ν k := by
  have hn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have h : (k : ℝ) + ν + 1 ≠ 0 := by linarith
  unfold Bessel.coeff
  rw [show (k : ℝ) + (ν + 1) + 1 = ((k : ℝ) + ν + 1) + 1 by ring,
    Real.Gamma_add_one h, mul_left_comm]
  simp only [one_div]
  rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ h, mul_one]

private theorem Bessel.summable {ν : ℝ} (hν : -1 < ν) (t : ℝ) :
    Summable (fun k : ℕ => Bessel.coeff ν k * t ^ k) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |t| + |ν| + 1)
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hkn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hka : 0 < (k : ℝ) + 1 := by positivity
  have hkb : 0 < (k : ℝ) + ν + 1 := by linarith
  have hden : 2 * |t| ≤ ((k : ℝ) + 1) * (k + ν + 1) := by
    calc
      2 * |t| ≤ (k : ℝ) + ν + 1 := by linarith [neg_abs_le ν]
      _ ≤ ((k : ℝ) + 1) * (k + ν + 1) := by nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Bessel.coeff_pos hν _), abs_of_pos (Bessel.coeff_pos hν _), pow_succ, abs_mul]
  have hstep : Bessel.coeff ν (k + 1) * (((k : ℝ) + 1) * (k + ν + 1)) =
      Bessel.coeff ν k := by
    rw [show Bessel.coeff ν (k + 1) * (((k : ℝ) + 1) * (k + ν + 1)) =
       ((k : ℝ) + ν + 1) * (((k : ℝ) + 1) * Bessel.coeff ν (k + 1)) by ring,
       Bessel.coeff_shift, Bessel.coeff_order hν]
  rw [← hstep]
  calc
    _ = (Bessel.coeff ν (k + 1) * |t ^ k|) * |t| := by ring
    _ ≤ (Bessel.coeff ν (k + 1) * |t ^ k|) *
        ((((k : ℝ) + 1) * (k + ν + 1)) / 2) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Bessel.coeff_pos hν _).le (abs_nonneg _))
    _ = _ := by ring

private noncomputable def Bessel.series (ν t : ℝ) : ℝ :=
  ∑' k : ℕ, Bessel.coeff ν k * t ^ k

private theorem Bessel.series_pos {ν t : ℝ} (hν : -1 < ν) (ht : 0 ≤ t) :
    0 < Bessel.series ν t := by
  have h := (Bessel.summable hν t).le_tsum 0
    (fun k _ => mul_nonneg (Bessel.coeff_pos hν k).le (pow_nonneg ht k))
  simp only [pow_zero, mul_one] at h
  exact (Bessel.coeff_pos hν 0).trans_le h

private theorem Bessel.series_deriv {ν : ℝ} (hν : -1 < ν) (t : ℝ) :
    HasDerivAt (Bessel.series ν) (Bessel.series (ν + 1) t) t := by
  let g := fun k : ℕ => fun z : ℝ => Bessel.coeff ν k * z ^ k
  let dg : ℕ → ℝ → ℝ
    | 0, _ => 0
    | n + 1, z => Bessel.coeff (ν + 1) n * z ^ n
  have hd (k : ℕ) (z : ℝ) : HasDerivAt (g k) (dg k z) z := by
    cases k with
    | zero => simpa [g, dg] using hasDerivAt_const z (Bessel.coeff ν 0)
    | succ k =>
      change HasDerivAt (fun z : ℝ => Bessel.coeff ν (k + 1) * z ^ (k + 1))
        (Bessel.coeff (ν + 1) k * z ^ k) z
      have h := ((hasDerivAt_id z).pow (k + 1)).const_mul (Bessel.coeff ν (k + 1))
      simp only [id_eq, Nat.cast_succ, Nat.add_sub_cancel, mul_one] at h
      rw [show Bessel.coeff ν (k + 1) * ((k + 1 : ℝ) * z ^ k) =
        Bessel.coeff (ν + 1) k * z ^ k by
          rw [← Bessel.coeff_shift ν k]
          ring] at h
      exact h
  let R := |t| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hu : Summable (fun k : ℕ => dg k R) := by
    apply (summable_nat_add_iff 1).mp
    exact Bessel.summable (by linarith : -1 < ν + 1) R
  have hbound (k : ℕ) (z : ℝ) (hz : z ∈ Ioo (-R) R) : ‖dg k z‖ ≤ dg k R := by
    cases k with
    | zero => simp [dg]
    | succ k =>
      simp only [dg, Real.norm_eq_abs, abs_mul, abs_of_pos (Bessel.coeff_pos (by linarith : -1 < ν + 1) k),
        abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) (abs_lt.mpr hz).le k)
        (Bessel.coeff_pos (by linarith : -1 < ν + 1) k).le
  have hzero : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have ht : t ∈ Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith)
  have H := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (fun k z _ => hd k z)
    hbound hzero (Bessel.summable hν 0) ht
  have hs : Summable (fun k : ℕ => dg k t) := by
    apply (summable_nat_add_iff 1).mp
    exact Bessel.summable (by linarith : -1 < ν + 1) t
  have hsum : (∑' k, dg k t) = Bessel.series (ν + 1) t := by
    simpa [Bessel.series, dg] using (hs.sum_add_tsum_nat_add 1).symm
  exact hsum ▸ H

private theorem Bessel.series_ode {ν : ℝ} (hν : -1 < ν) (t : ℝ) :
    t * Bessel.series (ν + 2) t + (ν + 1) * Bessel.series (ν + 1) t = Bessel.series ν t := by
  let g := fun k : ℕ => Bessel.coeff (ν + 2) k * t ^ (k + 1)
  let dg : ℕ → ℝ
    | 0 => 0
    | k + 1 => g k
  have hg : Summable g := by
    convert (Bessel.summable (by linarith : -1 < ν + 2) t).mul_left t using 1
    ext k
    dsimp [g]
    rw [pow_succ]
    ring
  have hdg : Summable dg := (summable_nat_add_iff 1).mp hg
  have hshift : (∑' k, dg k) = ∑' k, g k := by
    simpa [dg] using (hdg.sum_add_tsum_nat_add 1).symm
  have hterm (k : ℕ) : dg k + (ν + 1) * (Bessel.coeff (ν + 1) k * t ^ k) =
      Bessel.coeff ν k * t ^ k := by
    cases k with
    | zero =>
      simpa [dg] using Bessel.coeff_order hν 0
    | succ k =>
      change Bessel.coeff (ν + 2) k * t ^ (k + 1) +
        (ν + 1) * (Bessel.coeff (ν + 1) (k + 1) * t ^ (k + 1)) =
        Bessel.coeff ν (k + 1) * t ^ (k + 1)
      rw [show ν + 2 = (ν + 1) + 1 by ring, ← Bessel.coeff_shift (ν + 1) k,
        ← Bessel.coeff_order hν (k + 1), Nat.cast_succ]
      ring
  unfold Bessel.series
  rw [← tsum_mul_left, ← tsum_mul_left]
  have heq : (fun k : ℕ => t * (Bessel.coeff (ν + 2) k * t ^ k)) = g := by
    ext k
    dsimp [g]
    rw [pow_succ]
    ring
  rw [heq, ← hshift, ← hdg.tsum_add ((Bessel.summable (by linarith : -1 < ν + 1) t).mul_left _)]
  congr 1
  ext k
  exact hterm k
private noncomputable def Bessel.base (ν q c x : ℝ) : ℝ :=
  c * Bessel.series ν (q * x ^ 2)

private noncomputable def Bessel.value (ν q c x : ℝ) : ℝ :=
  x ^ ν * Bessel.base ν q c x

private noncomputable def Bessel.euler (ν q c x : ℝ) : ℝ :=
  x ^ ν * (ν * Bessel.base ν q c x + (2 * q * x ^ 2) * Bessel.base (ν + 1) q c x)

private theorem Bessel.base_deriv {ν : ℝ} (hν : -1 < ν) (q c x : ℝ) :
    HasDerivAt (Bessel.base ν q c) ((2 * q * x) * Bessel.base (ν + 1) q c x) x := by
  have ht : HasDerivAt (fun x : ℝ => q * x ^ 2) (2 * q * x) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul q using 1 <;> norm_num [id, mul_comm, mul_left_comm, mul_assoc]
  have hd := ((Bessel.series_deriv hν (q * x ^ 2)).comp x ht).const_mul c
  convert hd using 1
  · rfl
  · unfold Bessel.base
    ring

private theorem Bessel.value_pos {ν q c x : ℝ} (hν : -1 < ν) (hq : 0 ≤ q) (hc : 0 < c)
    (hx : 0 < x) : 0 < Bessel.value ν q c x :=
  mul_pos (Real.rpow_pos_of_pos hx _) (mul_pos hc (Bessel.series_pos hν (by positivity)))

private theorem Bessel.value_deriv {ν : ℝ} (hν : -1 < ν) (q c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Bessel.value ν q c) (Bessel.euler ν q c x / x) x := by
  have hd := (Real.hasDerivAt_rpow_const (p := ν) (Or.inl hx.ne')).mul
    (Bessel.base_deriv hν q c x)
  change HasDerivAt (fun y : ℝ => y ^ ν * Bessel.base ν q c y) _ x
  convert hd using 1
  rw [Real.rpow_sub_one hx.ne']
  unfold Bessel.euler
  field_simp

private theorem Bessel.euler_deriv {ν : ℝ} (hν : -1 < ν) (q c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Bessel.euler ν q c) (((ν ^ 2 + 4 * q * x ^ 2) / x) * Bessel.value ν q c x) x := by
  have htwice : HasDerivAt (fun y : ℝ => 2 * q * y ^ 2) (4 * q * x) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul (2 * q) using 1 <;> norm_num [id, mul_comm, mul_left_comm, mul_assoc]
  have hd := (Real.hasDerivAt_rpow_const (p := ν) (Or.inl hx.ne')).mul
    (((Bessel.base_deriv hν q c x).const_mul ν).add
      (htwice.mul (Bessel.base_deriv (by linarith : -1 < ν + 1) q c x)))
  unfold Bessel.euler
  convert hd using 1
  rw [Real.rpow_sub_one hx.ne']
  change _ = _ * (ν * Bessel.base ν q c x + (2 * q * x ^ 2) * Bessel.base (ν + 1) q c x) + _
  have hode : q * x ^ 2 * Bessel.base (ν + 1 + 1) q c x +
      (ν + 1) * Bessel.base (ν + 1) q c x = Bessel.base ν q c x := by
    rw [show ν + 1 + 1 = ν + 2 by ring]
    unfold Bessel.base
    linear_combination c * Bessel.series_ode hν (q * x ^ 2)
  unfold Bessel.value
  field_simp
  linear_combination -4 * q * x ^ 2 * hode

private theorem Bessel.value_eq {ν a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (∑' k : ℕ, Real.rpow (a * x / 2) (2 * (k : ℝ) + ν) /
        ((Nat.factorial k : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))) =
      Bessel.value ν (a ^ 2 / 4) ((a / 2) ^ ν) x := by
  have hax : 0 < a * x / 2 := by positivity
  unfold Bessel.value Bessel.base Bessel.series
  rw [← tsum_mul_left, ← tsum_mul_left]
  congr 1
  ext k
  change (a * x / 2) ^ (2 * (k : ℝ) + ν) / _ = _
  rw [add_comm, Real.rpow_add hax, show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_mul]
  have hpow : (a * x / 2) ^ (2 : ℕ) = a ^ 2 / 4 * x ^ 2 := by ring
  have hp : (a * x / 2) ^ ν = (a / 2) ^ ν * x ^ ν := by
    rw [show a * x / 2 = a / 2 * x by ring, Real.mul_rpow (by positivity) hx.le]
  rw [hpow, hp]
  unfold Bessel.coeff
  ring
private noncomputable def Bessel.wronskian (ν₁ ν₂ q₁ q₂ c₁ c₂ x : ℝ) : ℝ :=
  Bessel.euler ν₁ q₁ c₁ x * Bessel.value ν₂ q₂ c₂ x -
    Bessel.value ν₁ q₁ c₁ x * Bessel.euler ν₂ q₂ c₂ x

private theorem Bessel.wronskian_deriv {ν₁ ν₂ q₁ q₂ c₁ c₂ x : ℝ}
    (hν₁ : -1 < ν₁) (hν₂ : -1 < ν₂) (hx : 0 < x) :
    HasDerivAt (Bessel.wronskian ν₁ ν₂ q₁ q₂ c₁ c₂)
      (Bessel.value ν₁ q₁ c₁ x * Bessel.value ν₂ q₂ c₂ x / x *
        (ν₁ ^ 2 - ν₂ ^ 2 + 4 * (q₁ - q₂) * x ^ 2)) x := by
  have hu := Bessel.value_deriv hν₁ q₁ c₁ hx
  have hv := Bessel.value_deriv hν₂ q₂ c₂ hx
  have huE := Bessel.euler_deriv hν₁ q₁ c₁ hx
  have hvE := Bessel.euler_deriv hν₂ q₂ c₂ hx
  unfold Bessel.wronskian
  convert (huE.mul hv).sub (hu.mul hvE) using 1
  ring

private theorem Bessel.quotient_deriv {ν₁ ν₂ q₁ q₂ c₁ c₂ x : ℝ}
    (hν₁ : -1 < ν₁) (hν₂ : -1 < ν₂) (hx : 0 < x) (hv : 0 < Bessel.value ν₂ q₂ c₂ x) :
    HasDerivAt (fun x => Bessel.value ν₁ q₁ c₁ x / Bessel.value ν₂ q₂ c₂ x)
      (Bessel.wronskian ν₁ ν₂ q₁ q₂ c₁ c₂ x / (x * Bessel.value ν₂ q₂ c₂ x ^ 2)) x := by
  convert (Bessel.value_deriv hν₁ q₁ c₁ hx).div (Bessel.value_deriv hν₂ q₂ c₂ hx) hv.ne' using 1
  unfold Bessel.wronskian
  ring

private noncomputable def Bessel.cross (ν₁ ν₂ q₁ q₂ c₁ c₂ x : ℝ) : ℝ :=
  2 * q₁ * Bessel.base (ν₁ + 1) q₁ c₁ x * Bessel.base ν₂ q₂ c₂ x -
    2 * q₂ * Bessel.base ν₁ q₁ c₁ x * Bessel.base (ν₂ + 1) q₂ c₂ x

private theorem Bessel.wronskian_eq {ν₁ ν₂ q₁ q₂ c₁ c₂ x : ℝ} (hx : 0 < x) :
    Bessel.wronskian ν₁ ν₂ q₁ q₂ c₁ c₂ x = x ^ (ν₁ + ν₂) *
      ((ν₁ - ν₂) * Bessel.base ν₁ q₁ c₁ x * Bessel.base ν₂ q₂ c₂ x +
        x ^ 2 * Bessel.cross ν₁ ν₂ q₁ q₂ c₁ c₂ x) := by
  unfold Bessel.wronskian Bessel.euler Bessel.value Bessel.cross
  rw [Real.rpow_add hx]
  ring

private theorem Bessel.cross_continuous {ν₁ ν₂ : ℝ} (hν₁ : -1 < ν₁) (hν₂ : -1 < ν₂)
    (q₁ q₂ c₁ c₂ : ℝ) : Continuous (Bessel.cross ν₁ ν₂ q₁ q₂ c₁ c₂) := by
  have hb {ν : ℝ} (hν : -1 < ν) (q c : ℝ) : Continuous (Bessel.base ν q c) :=
    continuous_iff_continuousAt.mpr fun x => (Bessel.base_deriv hν q c x).continuousAt
  unfold Bessel.cross
  exact ((continuous_const.mul (hb (by linarith : -1 < ν₁ + 1) q₁ c₁)).mul (hb hν₂ q₂ c₂)).sub
    ((continuous_const.mul (hb hν₁ q₁ c₁)).mul (hb (by linarith : -1 < ν₂ + 1) q₂ c₂))

private theorem Bessel.wronskian_initial {ν₁ ν₂ q₁ q₂ c₁ c₂ : ℝ}
    (hν₂ : -1 < ν₂) (hν : ν₂ < ν₁) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ ε > 0, ∀ x ∈ Ioo 0 ε, 0 ≤ Bessel.wronskian ν₁ ν₂ q₁ q₂ c₁ c₂ x := by
  have hν₁ := hν₂.trans hν
  let g := fun x : ℝ => (ν₁ - ν₂) * Bessel.base ν₁ q₁ c₁ x * Bessel.base ν₂ q₂ c₂ x +
    x ^ 2 * Bessel.cross ν₁ ν₂ q₁ q₂ c₁ c₂ x
  have hb {ν : ℝ} (hν : -1 < ν) (q c : ℝ) : Continuous (Bessel.base ν q c) :=
    continuous_iff_continuousAt.mpr fun x => (Bessel.base_deriv hν q c x).continuousAt
  have hg : Continuous g := by
    dsimp only [g]
    exact ((continuous_const.mul (hb hν₁ q₁ c₁)).mul (hb hν₂ q₂ c₂)).add
      ((continuous_id.pow 2).mul (Bessel.cross_continuous hν₁ hν₂ q₁ q₂ c₁ c₂))
  have hg0 : 0 < g 0 := by
    simp only [g, Bessel.base, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]
    exact mul_pos (mul_pos (sub_pos.mpr hν) (mul_pos hc₁ (Bessel.series_pos hν₁ le_rfl)))
      (mul_pos hc₂ (Bessel.series_pos hν₂ le_rfl))
  obtain ⟨ε, hε, hsign⟩ := Metric.eventually_nhds_iff.mp
    (hg.continuousAt.eventually (lt_mem_nhds hg0))
  refine ⟨ε, hε, fun x hx => ?_⟩
  rw [Bessel.wronskian_eq hx.1]
  have hdist : dist x 0 < ε := by simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2
  exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (hsign hdist).le

private theorem Bessel.wronskian_zero {ν q₁ q₂ c₁ c₂ : ℝ} (hν : -1 < ν) :
    Tendsto (Bessel.wronskian ν ν q₁ q₂ c₁ c₂) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let p := ν + ν + 2
  have hp : 0 < p := by dsimp [p]; linarith
  let g := fun x : ℝ => x ^ p * Bessel.cross ν ν q₁ q₂ c₁ c₂ x
  have hg : Continuous g :=
    (Real.continuous_rpow_const hp.le).mul (Bessel.cross_continuous hν hν _ _ _ _)
  have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow hp.ne']
  have hlim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      hg.continuousAt.continuousWithinAt
    simpa only [hg0] using h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [Bessel.wronskian_eq hx', sub_self, zero_mul, zero_mul, zero_add]
  dsimp only [g, p]
  rw [Real.rpow_add hx', Real.rpow_two, mul_assoc]
private theorem Bessel.ratio_turning_point {f w d a b : ℝ → ℝ}
    (hd : AntitoneOn d (Ioi 0))
    (hw : ∀ x > 0, HasDerivAt w (a x * d x) x)
    (ha : ∀ x > 0, 0 < a x)
    (hf : ∀ x > 0, HasDerivAt f (w x / b x) x)
    (hb : ∀ x > 0, 0 < b x)
    (hinitial : ∃ ε > 0, ∀ x ∈ Ioo 0 ε, 0 ≤ w x) :
    MonotoneOn f (Ioi 0) ∨
    ∃ turn > 0, MonotoneOn f (Ioc 0 turn) ∧ AntitoneOn f (Ici turn) := by
  obtain ⟨ε, hε, hinit⟩ := hinitial
  have hfcont : ContinuousOn f (Ioi 0) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hwcont : ContinuousOn w (Ioi 0) := fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have hnegative {x : ℝ} (hx : 0 < x) (hwx : w x < 0) : d x < 0 := by
    by_contra! hdx
    have hmono : MonotoneOn w (Ioc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 x)
        (hwcont.mono fun y hy => hy.1) (fun y hy => (hw y (interior_subset hy).1).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      rw [interior_Ioc] at hy
      rw [(hw y hy.1).deriv]
      exact mul_nonneg (ha y hy.1).le (hdx.trans (hd hy.1 hx hy.2.le))
    let y := min x ε / 2
    have hy : 0 < y := half_pos (lt_min hx hε)
    have hyx : y < x := (half_lt_self (lt_min hx hε)).trans_le (min_le_left _ _)
    have hyε : y < ε := (half_lt_self (lt_min hx hε)).trans_le (min_le_right _ _)
    exact (not_lt_of_ge ((hinit y ⟨hy, hyε⟩).trans
      (hmono ⟨hy, hyx.le⟩ ⟨hx, le_rfl⟩ hyx.le))) hwx
  have hpersist {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hwx : w x < 0) : w y < 0 := by
    have hanti : AntitoneOn w (Ici x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici x)
        (hwcont.mono fun z hz => hx.trans_le hz) (fun z hz => (hw z (hx.trans_le (interior_subset hz))).differentiableAt.differentiableWithinAt) ?_
      intro z hz
      rw [interior_Ici] at hz
      have hzpos : 0 < z := hx.trans hz
      rw [(hw z hzpos).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (ha z hzpos).le
        ((hd hx hzpos hz.le).trans (hnegative hx hwx).le)
    exact (hanti (le_refl x) hxy hxy).trans_lt hwx
  let negative := {x : ℝ | 0 < x ∧ w x < 0}
  by_cases h : negative.Nonempty
  · have hlower : ε ∈ lowerBounds negative := by
      intro x hx
      exact le_of_not_gt fun hlt => (not_lt_of_ge (hinit x ⟨hx.1, hlt⟩)) hx.2
    have hbound : BddBelow negative := ⟨ε, hlower⟩
    have hturn : 0 < sInf negative := hε.trans_le (le_csInf h hlower)
    right
    refine ⟨sInf negative, hturn, ?_, ?_⟩
    · refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
        (hfcont.mono fun x hx => hx.1)
        (fun x hx => (hf x (interior_subset hx).1).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Ioc] at hx
      rw [(hf x hx.1).deriv]
      refine div_nonneg (le_of_not_gt fun hneg => ?_) (hb x hx.1).le
      exact (not_le_of_gt hx.2) (csInf_le hbound ⟨hx.1, hneg⟩)
    · refine antitoneOn_of_deriv_nonpos (convex_Ici _)
        (hfcont.mono fun x hx => hturn.trans_le hx) (fun x hx => (hf x (hturn.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt h hx
      rw [(hf x (hturn.trans hx)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (hpersist hy.1 hyx.le hy.2).le
        (hb x (hturn.trans hx)).le
  · left
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) hfcont (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    rw [(hf x hx).deriv]
    exact div_nonneg (le_of_not_gt fun hneg => h ⟨x, hx, hneg⟩) (hb x hx).le

private theorem Bessel.ratio_antitone_of_wronskian_limit {f w b : ℝ → ℝ}
    (hw : AntitoneOn w (Ioi 0))
    (hzero : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hf : ∀ x > 0, HasDerivAt f (w x / b x) x)
    (hb : ∀ x > 0, 0 < b x) :
    AntitoneOn f (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [isOpen_Ioi.interior_eq] at hx
  rw [(hf x hx).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (hb x hx).le
  have hle : ∀ᶠ y in 𝓝[>] (0 : ℝ), w x ≤ w y := by
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds hx)] with y hy hyx
    exact hw hy hx hyx.le
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hzero hle
theorem wishpool_solution : wishpool_target_prop := by
  intro ν₁ ν₂ a₁ a₂ hν₂ hν ha₁ ha
  have hν₁ := hν₂.trans_le hν
  have ha₂ := ha₁.trans_le ha
  let q₁ := a₁ ^ 2 / 4
  let q₂ := a₂ ^ 2 / 4
  let c₁ := (a₁ / 2) ^ ν₁
  let c₂ := (a₂ / 2) ^ ν₂
  have hq₁ : 0 ≤ q₁ := by dsimp [q₁]; positivity
  have hq₂ : 0 ≤ q₂ := by dsimp [q₂]; positivity
  have hq : q₁ ≤ q₂ := by
    dsimp [q₁, q₂]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha₁.le ha 2) (by norm_num)
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos (by positivity) _
  have hc₂ : 0 < c₂ := Real.rpow_pos_of_pos (by positivity) _
  let u := Bessel.value ν₁ q₁ c₁
  let v := Bessel.value ν₂ q₂ c₂
  let w := Bessel.wronskian ν₁ ν₂ q₁ q₂ c₁ c₂
  let f := fun x => u x / v x
  let d := fun x : ℝ => ν₁ ^ 2 - ν₂ ^ 2 + 4 * (q₁ - q₂) * x ^ 2
  let a := fun x => u x * v x / x
  let b := fun x => x * v x ^ 2
  have hu (x : ℝ) (hx : 0 < x) : 0 < u x := Bessel.value_pos hν₁ hq₁ hc₁ hx
  have hv (x : ℝ) (hx : 0 < x) : 0 < v x := Bessel.value_pos hν₂ hq₂ hc₂ hx
  have hapos (x : ℝ) (hx : 0 < x) : 0 < a x := div_pos (mul_pos (hu x hx) (hv x hx)) hx
  have hbpos (x : ℝ) (hx : 0 < x) : 0 < b x := mul_pos hx (pow_pos (hv x hx) 2)
  have hw (x : ℝ) (hx : 0 < x) : HasDerivAt w (a x * d x) x :=
    Bessel.wronskian_deriv hν₁ hν₂ hx
  have hf (x : ℝ) (hx : 0 < x) : HasDerivAt f (w x / b x) x :=
    Bessel.quotient_deriv hν₁ hν₂ hx (hv x hx)
  have hds : 4 * (q₁ - q₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hq)
  have hd : AntitoneOn d (Ioi 0) := by
    intro x hx y _ hxy
    exact add_le_add (le_refl _)
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (le_of_lt hx) hxy 2) hds)
  let ratio := fun x : ℝ =>
    (∑' k : ℕ, Real.rpow (a₁ * x / 2) (2 * (k : ℝ) + ν₁) /
        ((Nat.factorial k : ℝ) * Real.Gamma ((k : ℝ) + ν₁ + 1))) /
    (∑' k : ℕ, Real.rpow (a₂ * x / 2) (2 * (k : ℝ) + ν₂) /
        ((Nat.factorial k : ℝ) * Real.Gamma ((k : ℝ) + ν₂ + 1)))
  have heq (x : ℝ) (hx : 0 < x) : ratio x = f x := by
    dsimp only [ratio]
    rw [Bessel.value_eq ha₁ hx, Bessel.value_eq ha₂ hx]
  change MonotoneOn ratio (Ioi 0) ∨ AntitoneOn ratio (Ioi 0) ∨
    ∃ turn : ℝ, 0 < turn ∧
      ((MonotoneOn ratio (Ioc 0 turn) ∧ AntitoneOn ratio (Ici turn)) ∨
        (AntitoneOn ratio (Ioc 0 turn) ∧ MonotoneOn ratio (Ici turn)))
  rcases hν.eq_or_lt with he | hl
  · have hdnonpos (x : ℝ) : d x ≤ 0 := by
      dsimp only [d]
      rw [he, sub_self, zero_add]
      exact mul_nonpos_of_nonpos_of_nonneg hds (sq_nonneg x)
    have hwanti : AntitoneOn w (Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
        (fun x hx => (hw x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hw x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [isOpen_Ioi.interior_eq] at hx
      rw [(hw x hx).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (hapos x hx).le (hdnonpos x)
    have hwzero : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      dsimp only [w]
      rw [he]
      exact Bessel.wronskian_zero hν₁
    have hanti := Bessel.ratio_antitone_of_wronskian_limit hwanti hwzero hf hbpos
    right
    left
    intro x hx y hy hxy
    rw [heq x hx, heq y hy]
    exact hanti hx hy hxy
  · have hinitial := Bessel.wronskian_initial (q₁ := q₁) (q₂ := q₂) hν₂ hl hc₁ hc₂
    rcases Bessel.ratio_turning_point hd hw hapos hf hbpos hinitial with hmono | ⟨t, ht, hl, hr⟩
    · left
      intro x hx y hy hxy
      rw [heq x hx, heq y hy]
      exact hmono hx hy hxy
    · right
      right
      refine ⟨t, ht, Or.inl ⟨?_, ?_⟩⟩
      · intro x hx y hy hxy
        rw [heq x hx.1, heq y hy.1]
        exact hl hx hy hxy
      · intro x hx y hy hxy
        rw [heq x (ht.trans_le hx), heq y (ht.trans_le hy)]
        exact hr hx hy hxy
