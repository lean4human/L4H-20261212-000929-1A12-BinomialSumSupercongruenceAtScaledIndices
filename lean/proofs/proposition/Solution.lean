import Mathlib
import Target

open Finset

-- ============================================================
-- Part 1: Basic Ring.choose -> Nat.choose conversion
-- ============================================================

private lemma ring_choose_neg_eq (a k : ℕ) (ha : 1 ≤ a) :
    Ring.choose (-(a : ℤ)) k = (-1 : ℤ) ^ k * (Nat.choose (a + k - 1) k : ℤ) := by
  rw [Ring.choose_neg]
  have hcast : (a : ℤ) + (k : ℤ) - 1 = ((a + k - 1 : ℕ) : ℤ) := by omega
  rw [hcast, Ring.choose_natCast]
  rw [Int.negOnePow_def, Units.smul_def, zsmul_eq_mul]; simp

private lemma term_eq_nat_choose (m k : ℕ) (hm : 1 ≤ m) :
    Ring.choose (-(m : ℤ)) k * Ring.choose (-(3 * (m : ℤ))) k =
      ((Nat.choose (m + k - 1) k * Nat.choose (3 * m + k - 1) k : ℕ) : ℤ) := by
  have h3m : (3 * (m : ℤ)) = ((3 * m : ℕ) : ℤ) := by push_cast; ring
  rw [h3m, ring_choose_neg_eq m k hm, ring_choose_neg_eq (3 * m) k (by omega)]
  push_cast
  have hsq : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℤ) ^ k * (Nat.choose (m + k - 1) k : ℤ) *
        ((-1 : ℤ) ^ k * (Nat.choose (3 * m + k - 1) k : ℤ))
      = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) *
        ((Nat.choose (m + k - 1) k : ℤ) * (Nat.choose (3 * m + k - 1) k : ℤ)) := by ring
    _ = (Nat.choose (m + k - 1) k : ℤ) * (Nat.choose (3 * m + k - 1) k : ℤ) := by
        rw [hsq, one_mul]

-- ============================================================
-- Part 2: Unit-square sum lemma & p ∤ k telescoping
-- ============================================================

private lemma zmod_mul_inv_of_units {N : ℕ} {a b : ZMod N} (ha : IsUnit a) (hb : IsUnit b) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : IsUnit (a * b) := ha.mul hb
  apply hab.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ hab]
  symm
  calc a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by ring
    _ = 1 * 1 := by rw [ZMod.mul_inv_of_unit _ ha, ZMod.mul_inv_of_unit _ hb]
    _ = 1 := one_mul 1

private lemma zmod_pow_self_eq_zero (p k : ℕ) : ((p : ZMod (p ^ k)) ^ k) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma unit_inv_sq_sum_eq_zero (p j : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hj : 1 ≤ j) :
    ∑ u ∈ (Finset.range (p ^ j)).filter (fun u => ¬ p ∣ u),
      ((u : ZMod (p ^ j))⁻¹) ^ 2 = 0 := by
  have hcop2 : Nat.Coprime 2 (p ^ j) := by
    apply Nat.Coprime.pow_right
    exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega) h; omega)).symm
  have hcop3 : Nat.Coprime 3 (p ^ j) := by
    apply Nat.Coprime.pow_right
    exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega) h; omega)).symm
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  have : NeZero (p ^ j) := ⟨by omega⟩
  set S : ZMod (p ^ j) := ∑ u ∈ (Finset.range (p ^ j)).filter (fun u => ¬ p ∣ u),
      ((u : ZMod (p ^ j))⁻¹) ^ 2
  have h2u : IsUnit (2 : ZMod (p ^ j)) := (ZMod.isUnit_iff_coprime 2 (p ^ j)).mpr hcop2
  have h4S : S = (4 : ZMod (p ^ j)) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => (2 * u) % (p ^ j)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      refine ⟨Nat.mod_lt _ hpos, ?_⟩
      intro hdvd
      have hd1 : p ∣ p ^ j := dvd_pow_self p (by omega)
      have hd2 : p ∣ 2 * u := by
        have hmod := Nat.div_add_mod (2 * u) (p ^ j)
        have : p ∣ p ^ j * (2 * u / p ^ j) + (2 * u) % p ^ j :=
          dvd_add (dvd_mul_of_dvd_left hd1 _) hdvd
        rwa [hmod] at this
      rcases hp.dvd_mul.mp hd2 with h2 | hu'
      · have := Nat.le_of_dvd (by omega) h2; omega
      · exact hu.2 hu'
    · intro u1 hu1 u2 hu2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hu1 hu2
      have hz : ((2 * u1 : ℕ) : ZMod (p ^ j)) = ((2 * u2 : ℕ) : ZMod (p ^ j)) := by
        rw [← ZMod.natCast_mod (2 * u1), ← ZMod.natCast_mod (2 * u2), heq]
      push_cast at hz
      have hu_eq : (u1 : ZMod (p ^ j)) = (u2 : ZMod (p ^ j)) := h2u.mul_left_cancel hz
      have hval := congrArg ZMod.val hu_eq
      rw [ZMod.val_natCast_of_lt hu1.1, ZMod.val_natCast_of_lt hu2.1] at hval
      exact hval
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      let u := ZMod.val ((2 : ZMod (p ^ j))⁻¹ * (v : ZMod (p ^ j)))
      have hu_lt : u < p ^ j := ZMod.val_lt _
      have hu_cast : (u : ZMod (p ^ j)) = (2 : ZMod (p ^ j))⁻¹ * (v : ZMod (p ^ j)) :=
        ZMod.natCast_zmod_val _
      have h2u_eq : (2 * u) % p ^ j = v := by
        have h1 : ((2 * u : ℕ) : ZMod (p ^ j)) = (v : ZMod (p ^ j)) := by
          push_cast; rw [hu_cast, ← mul_assoc, ZMod.mul_inv_of_unit _ h2u, one_mul]
        have hval := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hv.1] at hval
        exact hval
      refine ⟨u, ?_, h2u_eq⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hu_lt, ?_⟩
      intro hdvd
      have hd1 : p ∣ p ^ j := dvd_pow_self p (by omega)
      have : p ∣ (2 * u) % p ^ j := by
        have hmod := Nat.div_add_mod (2 * u) (p ^ j)
        have h2 : p ∣ 2 * u := dvd_mul_of_dvd_right hdvd 2
        have h3 : p ∣ p ^ j * (2 * u / p ^ j) := dvd_mul_of_dvd_left hd1 _
        exact (Nat.dvd_add_right h3).mp (by rwa [hmod])
      rw [h2u_eq] at this
      exact hv.2 this
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      rw [ZMod.natCast_mod]
      push_cast
      have hcopu : Nat.Coprime u (p ^ j) := (hp.coprime_iff_not_dvd.mpr hu.2).symm.pow_right j
      have hu_unit : IsUnit (u : ZMod (p ^ j)) := (ZMod.isUnit_iff_coprime u (p ^ j)).mpr hcopu
      rw [zmod_mul_inv_of_units h2u hu_unit, mul_pow]
      have h2inv : (2 : ZMod (p ^ j)) * (2 : ZMod (p ^ j))⁻¹ = 1 := ZMod.mul_inv_of_unit 2 h2u
      symm
      calc (4 : ZMod (p ^ j)) * ((2 : ZMod (p ^ j))⁻¹ ^ 2 * (u : ZMod (p ^ j))⁻¹ ^ 2)
          = ((2 : ZMod (p ^ j)) * (2 : ZMod (p ^ j))⁻¹) ^ 2 * (u : ZMod (p ^ j))⁻¹ ^ 2 := by ring
        _ = 1 ^ 2 * (u : ZMod (p ^ j))⁻¹ ^ 2 := by rw [h2inv]
        _ = (u : ZMod (p ^ j))⁻¹ ^ 2 := by ring
  have h3S : S * (3 : ZMod (p ^ j)) = 0 := by
    have : (4 : ZMod (p ^ j)) * S - S = 0 := sub_eq_zero.mpr h4S.symm
    calc S * (3 : ZMod (p ^ j)) = (4 : ZMod (p ^ j)) * S - S := by ring
      _ = 0 := this
  have h3u : IsUnit (3 : ZMod (p ^ j)) := (ZMod.isUnit_iff_coprime 3 (p ^ j)).mpr hcop3
  exact h3u.mul_left_eq_zero.mp h3S

private lemma prod_Icc_split_dvd (p b s : ℕ) (hp : 0 < p) (hs : s < p) (f : ℕ → ℕ) :
    ∏ u ∈ Finset.Icc 1 (b * p + s), f u =
      (∏ i ∈ Finset.Icc 1 b, f (i * p)) *
      (∏ u ∈ (Finset.Icc 1 (b * p + s)).filter (fun u => ¬ p ∣ u), f u) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (b * p + s)) (fun u => p ∣ u)]
  congr 1
  symm
  refine Finset.prod_bij (fun i _ => i * p) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_filter] at hi ⊢
    exact ⟨⟨by nlinarith, by nlinarith⟩, dvd_mul_left p i⟩
  · intro i1 _ i2 _ h
    exact Nat.eq_of_mul_eq_mul_right hp h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu
    rcases hu.2 with ⟨i, rfl⟩
    refine ⟨i, ?_, mul_comm i p⟩
    simp only [Finset.mem_Icc]
    constructor
    · by_contra h0; push Not at h0; interval_cases i; omega
    · by_contra hgt; push Not at hgt; nlinarith
  · intro i _; rfl

private lemma prod_Icc_add_eq_choose_mul_fact (M K : ℕ) :
    ∏ u ∈ Finset.Icc 1 K, (M + u) = Nat.choose (M + K) K * K.factorial := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have h := Nat.add_one_mul_choose_eq (M + K) K
    have h1 : M + (K + 1) = M + K + 1 := by omega
    rw [h1, Nat.factorial_succ]
    calc Nat.choose (M + K) K * K.factorial * (M + K + 1)
        = ((M + K + 1) * Nat.choose (M + K) K) * K.factorial := by ring
      _ = (Nat.choose (M + K + 1) (K + 1) * (K + 1)) * K.factorial := by rw [h]
      _ = Nat.choose (M + K + 1) (K + 1) * ((K + 1) * K.factorial) := by ring

private lemma prod_Icc_id_eq_fact (K : ℕ) :
    ∏ u ∈ Finset.Icc 1 K, u = K.factorial := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

private lemma choose_add_mul_pow_zmod (p t a b s : ℕ) (hp : Nat.Prime p) (ht : 1 ≤ t) (hs : s < p) :
    (Nat.choose (a * p ^ t + (b * p + s)) (b * p + s) : ZMod (p ^ t)) =
      (Nat.choose (a * p ^ (t - 1) + b) b : ZMod (p ^ t)) := by
  set M := a * p ^ t
  set M' := a * p ^ (t - 1)
  have hM : M = M' * p := by
    simp only [M, M']
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel ht]
  set K := b * p + s
  set U := ∏ u ∈ (Finset.Icc 1 K).filter (fun u => ¬ p ∣ u), u
  set V := ∏ u ∈ (Finset.Icc 1 K).filter (fun u => ¬ p ∣ u), (M + u)
  have hnum := prod_Icc_split_dvd p b s hp.pos hs (fun u => M + u)
  have hden := prod_Icc_split_dvd p b s hp.pos hs (fun u => u)
  rw [prod_Icc_add_eq_choose_mul_fact] at hnum
  rw [prod_Icc_id_eq_fact] at hden
  have hnum_p : ∏ i ∈ Finset.Icc 1 b, (M + i * p) = p ^ b * (Nat.choose (M' + b) b * b.factorial) := by
    rw [← prod_Icc_add_eq_choose_mul_fact M' b]
    have : ∏ i ∈ Finset.Icc 1 b, (M + i * p) = ∏ i ∈ Finset.Icc 1 b, (p * (M' + i)) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [hM]; ring
    rw [this, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp
  have hden_p : ∏ i ∈ Finset.Icc 1 b, (i * p) = p ^ b * b.factorial := by
    rw [← prod_Icc_id_eq_fact b, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp [mul_comm]
  rw [hnum_p] at hnum
  rw [hden_p] at hden
  have hid : Nat.choose (M + K) K * U = Nat.choose (M' + b) b * V := by
    have hpos : 0 < p ^ b * b.factorial := mul_pos (pow_pos hp.pos b) (Nat.factorial_pos b)
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc p ^ b * b.factorial * (Nat.choose (M + K) K * U)
        = Nat.choose (M + K) K * (p ^ b * b.factorial * U) := by ring
      _ = Nat.choose (M + K) K * K.factorial := by rw [← hden]
      _ = p ^ b * (Nat.choose (M' + b) b * b.factorial) * V := hnum
      _ = p ^ b * b.factorial * (Nat.choose (M' + b) b * V) := by ring
  have hU_cop : Nat.Coprime U (p ^ t) := by
    apply Nat.Coprime.pow_right
    refine Nat.coprime_prod_left_iff.mpr (fun u hu => ?_)
    simp only [Finset.mem_filter] at hu
    exact (hp.coprime_iff_not_dvd.mpr hu.2).symm
  have hU_unit : IsUnit (U : ZMod (p ^ t)) := (ZMod.isUnit_iff_coprime U (p ^ t)).mpr hU_cop
  have hUV : (V : ZMod (p ^ t)) = (U : ZMod (p ^ t)) := by
    simp only [U, V, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun u _ => ?_)
    simp only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, zmod_pow_self_eq_zero, mul_zero, zero_add]
  have hid_z : (Nat.choose (M + K) K : ZMod (p ^ t)) * (U : ZMod (p ^ t)) =
      (Nat.choose (M' + b) b : ZMod (p ^ t)) * (U : ZMod (p ^ t)) := by
    have := congrArg (fun x : ℕ => (x : ZMod (p ^ t))) hid
    push_cast at this
    rwa [hUV] at this
  exact hU_unit.mul_right_cancel hid_z

private lemma s_not_dvd (p n r : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (p : ℤ) ^ (3 * r) ∣
      ∑ k ∈ (Finset.range (n * p ^ r + 1)).filter (fun k => ¬ p ∣ k),
        Ring.choose (-(n * p ^ r : ℤ)) k * Ring.choose (-(3 * (n * p ^ r : ℤ))) k := by
  set m := n * p ^ r
  have hm : 1 ≤ m := Nat.mul_pos hn (pow_pos hp.pos r)
  have hpos_pr : 0 < p ^ r := pow_pos hp.pos r
  have : NeZero (p ^ r) := ⟨by omega⟩
  let g : ℕ → ℕ → ℕ := fun t b =>
    Nat.choose (n * p ^ t + b) b * Nat.choose (3 * n * p ^ t + b) b
  have hg_cong : ∀ (t : ℕ) (k : ℕ), 1 ≤ t →
      (g t k : ZMod (p ^ t)) = (g (t - 1) (k / p) : ZMod (p ^ t)) := by
    intro t k ht
    have hdiv := (Nat.div_add_mod k p).symm
    have hmod := Nat.mod_lt k hp.pos
    rw [mul_comm] at hdiv
    simp only [g, Nat.cast_mul]
    conv_lhs => rw [hdiv]
    rw [choose_add_mul_pow_zmod p t n (k / p) (k % p) hp ht hmod,
        choose_add_mul_pow_zmod p t (3 * n) (k / p) (k % p) hp ht hmod]
  let Tsum : ℕ → ZMod (p ^ r) := fun j =>
    ∑ q ∈ Finset.range (n * p ^ (r - j)),
      (g (r - j) q : ZMod (p ^ r)) *
      (∑ u ∈ (Finset.range (p ^ j)).filter (fun u => ¬ p ∣ u),
        (((q * p ^ j + u : ℕ) : ZMod (p ^ r))⁻¹) ^ 2)
  have hTsum_r : Tsum r = 0 := by
    simp only [Tsum, Nat.sub_self, pow_zero, mul_one]
    refine Finset.sum_eq_zero (fun q _ => ?_)
    have hinner : ∑ u ∈ (Finset.range (p ^ r)).filter (fun u => ¬ p ∣ u),
        (((q * p ^ r + u : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
      have h1 : ∀ u, ((q * p ^ r + u : ℕ) : ZMod (p ^ r)) = (u : ZMod (p ^ r)) := by
        intro u
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, zmod_pow_self_eq_zero, mul_zero, zero_add]
      simp_rw [h1]
      exact unit_inv_sq_sum_eq_zero p r hp hp5 hr
    rw [hinner, mul_zero]
  have hTsum_step : ∀ j, 1 ≤ j → j < r → Tsum j = Tsum (j + 1) := by
    intro j hj hjr
    have hpos_pj : 0 < p ^ j := pow_pos hp.pos j
    have : NeZero (p ^ j) := ⟨by omega⟩
    have hdvd_pow : p ^ j ∣ p ^ r := pow_dvd_pow p (by omega)
    have hinner_zero : ∀ q : ℕ,
        ZMod.castHom hdvd_pow (ZMod (p ^ j))
          (∑ u ∈ (Finset.range (p ^ j)).filter (fun u => ¬ p ∣ u),
            (((q * p ^ j + u : ℕ) : ZMod (p ^ r))⁻¹) ^ 2) = 0 := by
      intro q
      rw [map_sum]
      have hterm : ∀ u ∈ (Finset.range (p ^ j)).filter (fun u => ¬ p ∣ u),
          ZMod.castHom hdvd_pow (ZMod (p ^ j)) ((((q * p ^ j + u : ℕ) : ZMod (p ^ r))⁻¹) ^ 2) =
          ((u : ZMod (p ^ j))⁻¹) ^ 2 := by
        intro u hu
        simp only [Finset.mem_filter] at hu
        rw [map_pow]
        congr 1
        have hcop_r : Nat.Coprime (q * p ^ j + u) (p ^ r) := by
          apply Nat.Coprime.pow_right
          refine (hp.coprime_iff_not_dvd.mpr ?_).symm
          intro hd
          have h1 : p ∣ q * p ^ j := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q
          exact hu.2 ((Nat.dvd_add_right h1).mp hd)
        have hcop_j : Nat.Coprime u (p ^ j) := (hp.coprime_iff_not_dvd.mpr hu.2).symm.pow_right j
        have hu_r : IsUnit ((q * p ^ j + u : ℕ) : ZMod (p ^ r)) :=
          (ZMod.isUnit_iff_coprime _ _).mpr hcop_r
        have hu_j : IsUnit (u : ZMod (p ^ j)) :=
          (ZMod.isUnit_iff_coprime _ _).mpr hcop_j
        have hcast_eq : ZMod.castHom hdvd_pow (ZMod (p ^ j)) ((q * p ^ j + u : ℕ) : ZMod (p ^ r)) =
            (u : ZMod (p ^ j)) := by
          rw [map_natCast]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, zmod_pow_self_eq_zero, mul_zero, zero_add]
        apply hu_j.mul_left_cancel
        rw [ZMod.mul_inv_of_unit _ hu_j, ← hcast_eq, ← map_mul, ZMod.mul_inv_of_unit _ hu_r, map_one]
      rw [Finset.sum_congr rfl hterm]
      exact unit_inv_sq_sum_eq_zero p j hp hp5 hj
    have hrepl : Tsum j =
        ∑ q ∈ Finset.range (n * p ^ (r - j)),
          (g (r - (j + 1)) (q / p) : ZMod (p ^ r)) *
          (∑ u ∈ (Finset.range (p ^ j)).filter (fun u => ¬ p ∣ u),
            (((q * p ^ j + u : ℕ) : ZMod (p ^ r))⁻¹) ^ 2) := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      have hdiff_mod : (((g (r - j) q : ℤ) - (g (r - (j + 1)) (q / p) : ℤ) : ℤ) : ZMod (p ^ (r - j))) = 0 := by
        have h1 := hg_cong (r - j) q (by omega)
        have hsub : r - j - 1 = r - (j + 1) := by omega
        rw [hsub] at h1
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
        exact sub_eq_zero.mpr h1
      have hdvd_g : ((p ^ (r - j) : ℕ) : ℤ) ∣ ((g (r - j) q : ℤ) - (g (r - (j + 1)) (q / p) : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiff_mod
      rcases hdvd_g with ⟨Δ, hΔ⟩
      set S_in : ZMod (p ^ r) := ∑ u ∈ (Finset.range (p ^ j)).filter (fun u => ¬ p ∣ u),
        (((q * p ^ j + u : ℕ) : ZMod (p ^ r))⁻¹) ^ 2
      have hS_in_dvd : p ^ j ∣ ZMod.val S_in := by
        have h0 := hinner_zero q
        have hval_eq : ZMod.castHom hdvd_pow (ZMod (p ^ j)) S_in = (ZMod.val S_in : ZMod (p ^ j)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val S_in]
          rw [map_natCast]
        rw [hval_eq] at h0
        exact (ZMod.natCast_eq_zero_iff _ _).mp h0
      rcases hS_in_dvd with ⟨w, hw⟩
      have hS_in_eq : S_in = ((p ^ j : ℕ) : ZMod (p ^ r)) * (w : ZMod (p ^ r)) := by
        rw [← ZMod.natCast_zmod_val S_in, hw]; push_cast; rfl
      have hdiff_eq : (g (r - j) q : ZMod (p ^ r)) - (g (r - (j + 1)) (q / p) : ZMod (p ^ r)) =
          ((p ^ (r - j) : ℕ) : ZMod (p ^ r)) * (Δ : ZMod (p ^ r)) := by
        have := congrArg (fun x : ℤ => (x : ZMod (p ^ r))) hΔ
        push_cast at this ⊢
        exact this
      have hprod_zero : ((g (r - j) q : ZMod (p ^ r)) - (g (r - (j + 1)) (q / p) : ZMod (p ^ r))) * S_in = 0 := by
        rw [hdiff_eq, hS_in_eq]
        have hpow : ((p ^ (r - j) : ℕ) : ZMod (p ^ r)) * ((p ^ j : ℕ) : ZMod (p ^ r)) = 0 := by
          rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
        calc ((p ^ (r - j) : ℕ) : ZMod (p ^ r)) * (Δ : ZMod (p ^ r)) *
              (((p ^ j : ℕ) : ZMod (p ^ r)) * (w : ZMod (p ^ r)))
            = (((p ^ (r - j) : ℕ) : ZMod (p ^ r)) * ((p ^ j : ℕ) : ZMod (p ^ r))) *
              ((Δ : ZMod (p ^ r)) * (w : ZMod (p ^ r))) := by ring
          _ = 0 * _ := by rw [hpow]
          _ = 0 := zero_mul _
      exact sub_eq_zero.mp (by rw [← sub_mul]; exact hprod_zero)
    rw [hrepl]
    have hpow_split : n * p ^ (r - j) = n * p ^ (r - (j + 1)) * p := by
      rw [mul_assoc, ← pow_succ]
      congr 2; omega
    rw [hpow_split]
    have hrange_split : ∀ (A : ℕ) (F : ℕ → ZMod (p ^ r)),
        ∑ q ∈ Finset.range (A * p), F q =
          ∑ c ∈ Finset.range A, ∑ s ∈ Finset.range p, F (c * p + s) := by
      intro A F
      induction A with
      | zero => simp
      | succ A ih =>
        rw [Nat.add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    rw [hrange_split]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have hdiv_cs : ∀ s ∈ Finset.range p, (c * p + s) / p = c := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [mul_comm c p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hs, add_zero]
    have hfactor : ∑ s ∈ Finset.range p,
        (g (r - (j + 1)) ((c * p + s) / p) : ZMod (p ^ r)) *
          (∑ u ∈ (Finset.range (p ^ j)).filter (fun u => ¬ p ∣ u),
            ((((c * p + s) * p ^ j + u : ℕ) : ZMod (p ^ r))⁻¹) ^ 2) =
        (g (r - (j + 1)) c : ZMod (p ^ r)) *
          ∑ s ∈ Finset.range p, ∑ u ∈ (Finset.range (p ^ j)).filter (fun u => ¬ p ∣ u),
            ((((c * p + s) * p ^ j + u : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      rw [hdiv_cs s hs]
    rw [hfactor]
    congr 1
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun su _ => su.1 * p ^ j + su.2) ?_ ?_ ?_ ?_
    · intro ⟨s, u⟩ hsu
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hsu ⊢
      refine ⟨?_, ?_⟩
      · rw [pow_succ']
        have h1 : (s + 1) * p ^ j ≤ p * p ^ j := Nat.mul_le_mul_right _ hsu.1
        nlinarith
      · intro hd
        have h1 : p ∣ s * p ^ j := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) s
        exact hsu.2.2 ((Nat.dvd_add_right h1).mp hd)
    · intro ⟨s1, u1⟩ h1 ⟨s2, u2⟩ h2 heq
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at h1 h2
      have hu1 : u1 < p ^ j := h1.2.1
      have hu2 : u2 < p ^ j := h2.2.1
      have hs : s1 = s2 := by
        have d1 : (s1 * p ^ j + u1) / p ^ j = s1 := by
          rw [mul_comm s1 (p ^ j), Nat.mul_add_div hpos_pj, Nat.div_eq_of_lt hu1, add_zero]
        have d2 : (s2 * p ^ j + u2) / p ^ j = s2 := by
          rw [mul_comm s2 (p ^ j), Nat.mul_add_div hpos_pj, Nat.div_eq_of_lt hu2, add_zero]
        rw [← d1, ← d2, heq]
      subst hs
      have hu_eq : u1 = u2 := Nat.add_left_cancel heq
      subst hu_eq
      rfl
    · intro u' hu'
      simp only [Finset.mem_filter, Finset.mem_range] at hu'
      refine ⟨(u' / p ^ j, u' % p ^ j), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter]
        refine ⟨?_, Nat.mod_lt _ hpos_pj, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul hpos_pj, ← pow_succ']
          exact hu'.1
        · intro hd
          have h1 : p ∣ p ^ j * (u' / p ^ j) := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
          have hmod := Nat.div_add_mod u' (p ^ j)
          exact hu'.2 (by rw [← hmod]; exact dvd_add h1 hd)
      · rw [mul_comm]; exact Nat.div_add_mod u' (p ^ j)
    · intro ⟨s, u⟩ _
      congr 2
      have : (c * p + s) * p ^ j + u = c * p ^ (j + 1) + (s * p ^ j + u) := by
        rw [pow_succ]; ring
      rw [this]
  have hTsum_1 : Tsum 1 = 0 := by
    have haux : ∀ d, d ≤ r - 1 → Tsum (r - d) = 0 := by
      intro d hd
      induction d with
      | zero => simp [hTsum_r]
      | succ d ih =>
        have h1 : r - (d + 1) + 1 = r - d := by omega
        rw [hTsum_step (r - (d + 1)) (by omega) (by omega), h1]
        exact ih (by omega)
    have := haux (r - 1) le_rfl
    have hr1 : r - (r - 1) = 1 := by omega
    rwa [hr1] at this
  have hsum_k_eq :
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ p ∣ k),
        (g r (k - 1) : ZMod (p ^ r)) * ((k : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
    have hfilt : (Finset.range (m + 1)).filter (fun k => ¬ p ∣ k) =
        (Finset.range m).filter (fun k => ¬ p ∣ k) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      have hm_dvd : p ∣ m := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) n
      simp [hm_dvd]
    rw [hfilt, ← hTsum_1]
    simp only [Tsum, pow_one]
    have hsum_prod :
        ∑ q ∈ Finset.range (n * p ^ (r - 1)),
          (g (r - 1) q : ZMod (p ^ r)) *
            ∑ u ∈ (Finset.range p).filter (fun u => ¬ p ∣ u),
              (((q * p + u : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 =
        ∑ qu ∈ (Finset.range (n * p ^ (r - 1))) ×ˢ ((Finset.range p).filter (fun u => ¬ p ∣ u)),
          (g (r - 1) qu.1 : ZMod (p ^ r)) * (((qu.1 * p + qu.2 : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.mul_sum]
    rw [hsum_prod]
    symm
    refine Finset.sum_bij (fun qu _ => qu.1 * p + qu.2) ?_ ?_ ?_ ?_
    · intro ⟨q, u⟩ hqu
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqu ⊢
      refine ⟨?_, ?_⟩
      · have hmp : m = n * p ^ (r - 1) * p := by
          simp only [m]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
        rw [hmp]
        have : (q + 1) * p ≤ n * p ^ (r - 1) * p := Nat.mul_le_mul_right p hqu.1
        nlinarith
      · intro hd
        exact hqu.2.2 ((Nat.dvd_add_right (dvd_mul_left p q)).mp hd)
    · intro ⟨q1, u1⟩ h1 ⟨q2, u2⟩ h2 heq
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at h1 h2
      have hq : q1 = q2 := by
        have d1 : (q1 * p + u1) / p = q1 := by
          rw [mul_comm q1 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h1.2.1, add_zero]
        have d2 : (q2 * p + u2) / p = q2 := by
          rw [mul_comm q2 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h2.2.1, add_zero]
        rw [← d1, ← d2, heq]
      subst hq
      have hu_eq : u1 = u2 := Nat.add_left_cancel heq
      subst hu_eq
      rfl
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨(k / p, k % p), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter]
        refine ⟨?_, Nat.mod_lt _ hp.pos, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul hp.pos]
          have hmp : n * p ^ (r - 1) * p = m := by
            simp only [m]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
          rw [hmp]
          exact hk.1
        · intro hd
          have hmod := Nat.div_add_mod k p
          exact hk.2 (by rw [← hmod]; exact dvd_add (dvd_mul_right p _) hd)
      · rw [mul_comm]; exact Nat.div_add_mod k p
    · intro ⟨q, u⟩ hqu
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqu
      have hu_pos : 1 ≤ u := by
        by_contra h0; push Not at h0; interval_cases u; exact hqu.2.2 (dvd_zero p)
      have hdiv_sub : (q * p + u - 1) / p = q := by
        have h1 : q * p + u - 1 = p * q + (u - 1) := by ring_nf; omega
        rw [h1, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
      have hg_eq : (g r (q * p + u - 1) : ZMod (p ^ r)) = (g (r - 1) q : ZMod (p ^ r)) := by
        rw [hg_cong r (q * p + u - 1) hr, hdiv_sub]
      rw [hg_eq]
  have hterm_dvd : ∀ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ p ∣ k),
      p ^ r ∣ Nat.choose (m + k - 1) k ∧ p ^ r ∣ Nat.choose (3 * m + k - 1) k := by
    intro k hk
    simp only [Finset.mem_filter] at hk
    have hk_pos : 1 ≤ k := by
      by_contra h0; push Not at h0; interval_cases k; exact hk.2 (dvd_zero p)
    have hcop : Nat.Coprime (p ^ r) k := (hp.coprime_iff_not_dvd.mpr hk.2).pow_left r
    have hchoose_id : ∀ M : ℕ, 1 ≤ M → k * Nat.choose (M + k - 1) k = M * Nat.choose (M + k - 1) (k - 1) := by
      intro M hM
      have h := Nat.choose_succ_right_eq (M + k - 1) (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : M + k - 1 - (k - 1) = M := by omega
      rw [h1, h2] at h
      linarith
    constructor
    · apply hcop.dvd_of_dvd_mul_left
      rw [hchoose_id m hm]
      exact dvd_mul_of_dvd_left (dvd_mul_left (p ^ r) n) _
    · apply hcop.dvd_of_dvd_mul_left
      rw [hchoose_id (3 * m) (by omega)]
      have : p ^ r ∣ 3 * m := dvd_mul_of_dvd_right (dvd_mul_left (p ^ r) n) 3
      exact dvd_mul_of_dvd_left this _
  have hsum_eq :
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ p ∣ k),
        Ring.choose (-(m : ℤ)) k * Ring.choose (-(3 * (m : ℤ))) k =
      ((p : ℤ) ^ (2 * r)) *
        ((∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ p ∣ k),
          (Nat.choose (m + k - 1) k / p ^ r) * (Nat.choose (3 * m + k - 1) k / p ^ r) : ℕ) : ℤ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [term_eq_nat_choose m k hm]
    rcases hterm_dvd k hk with ⟨h1, h2⟩
    have hq1 : Nat.choose (m + k - 1) k = p ^ r * (Nat.choose (m + k - 1) k / p ^ r) :=
      (Nat.mul_div_cancel' h1).symm
    have hq2 : Nat.choose (3 * m + k - 1) k = p ^ r * (Nat.choose (3 * m + k - 1) k / p ^ r) :=
      (Nat.mul_div_cancel' h2).symm
    conv_lhs => rw [hq1, hq2]
    push_cast
    have h2r : (p : ℤ) ^ (2 * r) = (p : ℤ) ^ r * (p : ℤ) ^ r := by
      rw [← pow_add]; congr 1; omega
    rw [h2r]; ring
  have hcast_m : (n : ℤ) * (p : ℤ) ^ r = (m : ℤ) := by simp [m]
  simp_rw [hcast_m]
  rw [hsum_eq]
  have h3r : (p : ℤ) ^ (3 * r) = (p : ℤ) ^ (2 * r) * (p : ℤ) ^ r := by
    rw [← pow_add]; congr 1; omega
  rw [h3r]
  apply mul_dvd_mul_left
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast, Nat.cast_sum]
  simp only [Nat.cast_mul]
  have hq_zmod :
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ p ∣ k),
        ((Nat.choose (m + k - 1) k / p ^ r : ℕ) : ZMod (p ^ r)) *
          ((Nat.choose (3 * m + k - 1) k / p ^ r : ℕ) : ZMod (p ^ r)) =
      (3 * (n : ZMod (p ^ r)) ^ 2) *
        ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ p ∣ k),
          (g r (k - 1) : ZMod (p ^ r)) * ((k : ZMod (p ^ r))⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := hk
    simp only [Finset.mem_filter] at hk
    have hk_pos : 1 ≤ k := by
      by_contra h0; push Not at h0; interval_cases k; exact hk.2 (dvd_zero p)
    have hcopk : Nat.Coprime k (p ^ r) := (hp.coprime_iff_not_dvd.mpr hk.2).symm.pow_right r
    have hku : IsUnit (k : ZMod (p ^ r)) := (ZMod.isUnit_iff_coprime k (p ^ r)).mpr hcopk
    rcases hterm_dvd k hk' with ⟨h1, h2⟩
    have hchoose_id : ∀ M : ℕ, 1 ≤ M → k * Nat.choose (M + k - 1) k = M * Nat.choose (M + k - 1) (k - 1) := by
      intro M hM
      have h := Nat.choose_succ_right_eq (M + k - 1) (k - 1)
      have h1' : k - 1 + 1 = k := by omega
      have h2' : M + k - 1 - (k - 1) = M := by omega
      rw [h1', h2'] at h
      linarith
    have hkq1 : k * (Nat.choose (m + k - 1) k / p ^ r) = n * Nat.choose (m + k - 1) (k - 1) := by
      apply Nat.eq_of_mul_eq_mul_left hpos_pr
      calc p ^ r * (k * (Nat.choose (m + k - 1) k / p ^ r))
          = k * (p ^ r * (Nat.choose (m + k - 1) k / p ^ r)) := by ring
        _ = k * Nat.choose (m + k - 1) k := by rw [Nat.mul_div_cancel' h1]
        _ = m * Nat.choose (m + k - 1) (k - 1) := hchoose_id m hm
        _ = p ^ r * (n * Nat.choose (m + k - 1) (k - 1)) := by simp only [m]; ring
    have hkq2 : k * (Nat.choose (3 * m + k - 1) k / p ^ r) =
        3 * n * Nat.choose (3 * m + k - 1) (k - 1) := by
      apply Nat.eq_of_mul_eq_mul_left hpos_pr
      calc p ^ r * (k * (Nat.choose (3 * m + k - 1) k / p ^ r))
          = k * (p ^ r * (Nat.choose (3 * m + k - 1) k / p ^ r)) := by ring
        _ = k * Nat.choose (3 * m + k - 1) k := by rw [Nat.mul_div_cancel' h2]
        _ = (3 * m) * Nat.choose (3 * m + k - 1) (k - 1) := hchoose_id (3 * m) (by omega)
        _ = p ^ r * (3 * n * Nat.choose (3 * m + k - 1) (k - 1)) := by simp only [m]; ring
    have hz1 : ((Nat.choose (m + k - 1) k / p ^ r : ℕ) : ZMod (p ^ r)) =
        (n : ZMod (p ^ r)) * (Nat.choose (m + k - 1) (k - 1) : ZMod (p ^ r)) * (k : ZMod (p ^ r))⁻¹ := by
      have := congrArg (fun x : ℕ => (x : ZMod (p ^ r))) hkq1
      push_cast at this
      apply hku.mul_left_cancel
      rw [this]
      symm
      calc (k : ZMod (p ^ r)) * ((n : ZMod (p ^ r)) * (Nat.choose (m + k - 1) (k - 1) : ZMod (p ^ r)) *
            (k : ZMod (p ^ r))⁻¹)
          = ((k : ZMod (p ^ r)) * (k : ZMod (p ^ r))⁻¹) *
            ((n : ZMod (p ^ r)) * (Nat.choose (m + k - 1) (k - 1) : ZMod (p ^ r))) := by ring
        _ = 1 * _ := by rw [ZMod.mul_inv_of_unit _ hku]
        _ = _ := one_mul _
    have hz2 : ((Nat.choose (3 * m + k - 1) k / p ^ r : ℕ) : ZMod (p ^ r)) =
        (3 * (n : ZMod (p ^ r))) * (Nat.choose (3 * m + k - 1) (k - 1) : ZMod (p ^ r)) *
          (k : ZMod (p ^ r))⁻¹ := by
      have := congrArg (fun x : ℕ => (x : ZMod (p ^ r))) hkq2
      push_cast at this
      apply hku.mul_left_cancel
      rw [this]
      symm
      calc (k : ZMod (p ^ r)) * ((3 * (n : ZMod (p ^ r))) *
            (Nat.choose (3 * m + k - 1) (k - 1) : ZMod (p ^ r)) * (k : ZMod (p ^ r))⁻¹)
          = ((k : ZMod (p ^ r)) * (k : ZMod (p ^ r))⁻¹) *
            ((3 * (n : ZMod (p ^ r))) * (Nat.choose (3 * m + k - 1) (k - 1) : ZMod (p ^ r))) := by ring
        _ = 1 * _ := by rw [ZMod.mul_inv_of_unit _ hku]
        _ = _ := one_mul _
    rw [hz1, hz2]
    have hg_eq : (g r (k - 1) : ZMod (p ^ r)) =
        (Nat.choose (m + k - 1) (k - 1) : ZMod (p ^ r)) *
          (Nat.choose (3 * m + k - 1) (k - 1) : ZMod (p ^ r)) := by
      simp only [g, m]
      have h1' : n * p ^ r + (k - 1) = n * p ^ r + k - 1 := by omega
      have h2' : 3 * n * p ^ r + (k - 1) = 3 * (n * p ^ r) + k - 1 := by
        have : 3 * n * p ^ r = 3 * (n * p ^ r) := by ring
        omega
      rw [h1', h2']
      push_cast; rfl
    rw [hg_eq]
    ring
  rw [hq_zmod, hsum_k_eq, mul_zero]

-- ============================================================
-- Part 3A: p-adic divisibility predicate padicGe on ℚ
-- ============================================================

private def padicGe (p e : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = ((p : ℚ) ^ e) * (a : ℚ) / (b : ℚ)

private lemma padicGe_zero (p e : ℕ) : padicGe p e 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

private lemma padicGe_mono {p e1 e2 : ℕ} {q : ℚ} (h : padicGe p e2 q) (hle : e1 ≤ e2) :
    padicGe p e1 q := by
  rcases h with ⟨a, b, hcop, hq⟩
  refine ⟨a * (p : ℤ) ^ (e2 - e1), b, hcop, ?_⟩
  rw [hq]
  push_cast
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hle, mul_comm]

private lemma padicGe_add {p e : ℕ} {q1 q2 : ℚ} (h1 : padicGe p e q1) (h2 : padicGe p e q2)
    (hp : Nat.Prime p) : padicGe p e (q1 + q2) := by
  rcases h1 with ⟨a1, b1, hc1, rfl⟩
  rcases h2 with ⟨a2, b2, hc2, rfl⟩
  have hb1 : (b1 : ℚ) ≠ 0 := by
    have : b1 ≠ 0 := by intro h; subst h; simp [Nat.coprime_zero_left] at hc1; exact hp.ne_one hc1
    exact Nat.cast_ne_zero.mpr this
  have hb2 : (b2 : ℚ) ≠ 0 := by
    have : b2 ≠ 0 := by intro h; subst h; simp [Nat.coprime_zero_left] at hc2; exact hp.ne_one hc2
    exact Nat.cast_ne_zero.mpr this
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, hc1.mul_left hc2, ?_⟩
  push_cast
  field_simp [hb1, hb2]

private lemma padicGe_neg {p e : ℕ} {q : ℚ} (h : padicGe p e q) : padicGe p e (-q) := by
  rcases h with ⟨a, b, hc, rfl⟩
  refine ⟨-a, b, hc, ?_⟩
  push_cast; ring

private lemma padicGe_sub {p e : ℕ} {q1 q2 : ℚ} (h1 : padicGe p e q1) (h2 : padicGe p e q2)
    (hp : Nat.Prime p) : padicGe p e (q1 - q2) := by
  rw [sub_eq_add_neg]
  exact padicGe_add h1 (padicGe_neg h2) hp

private lemma padicGe_mul {p e1 e2 : ℕ} {q1 q2 : ℚ} (h1 : padicGe p e1 q1) (h2 : padicGe p e2 q2) :
    padicGe p (e1 + e2) (q1 * q2) := by
  rcases h1 with ⟨a1, b1, hc1, rfl⟩
  rcases h2 with ⟨a2, b2, hc2, rfl⟩
  refine ⟨a1 * a2, b1 * b2, hc1.mul_left hc2, ?_⟩
  push_cast
  rw [pow_add]
  ring

private lemma padicGe_pow {p e : ℕ} {q : ℚ} (h : padicGe p e q) (k : ℕ) :
    padicGe p (k * e) (q ^ k) := by
  induction k with
  | zero => exact ⟨1, 1, Nat.coprime_one_left p, by simp⟩
  | succ k ih =>
    rw [pow_succ, Nat.add_mul, one_mul]
    exact padicGe_mul ih h

private lemma padicGe_sum {ι : Type*} {p e : ℕ} (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, padicGe p e (f i)) : padicGe p e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicGe_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact padicGe_add (hf x (Finset.mem_insert_self x s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) hp

private lemma padicGe_int {p e : ℕ} {z : ℤ} (hd : (p : ℤ) ^ e ∣ z) : padicGe p e (z : ℚ) := by
  rcases hd with ⟨c, rfl⟩
  refine ⟨c, 1, Nat.coprime_one_left p, ?_⟩
  push_cast; ring

private lemma padicGe_int_zero (p : ℕ) (z : ℤ) : padicGe p 0 (z : ℚ) :=
  ⟨z, 1, Nat.coprime_one_left p, by simp⟩

private lemma padicGe_int_iff {p e : ℕ} {z : ℤ} (hp : Nat.Prime p) :
    padicGe p e (z : ℚ) ↔ (p : ℤ) ^ e ∣ z := by
  constructor
  · intro ⟨a, b, hc, hq⟩
    have hb0 : b ≠ 0 := by intro h; subst h; simp [Nat.coprime_zero_left] at hc; exact hp.ne_one hc
    have hb_q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    have hmul : (z : ℚ) * (b : ℚ) = (p : ℚ) ^ e * (a : ℚ) := by
      rw [hq]; field_simp [hb_q]
    have hmul_z : z * (b : ℤ) = (p : ℤ) ^ e * a := by exact_mod_cast hmul
    have hcop_z : IsCoprime ((p : ℤ) ^ e) (b : ℤ) := by
      have : Nat.Coprime (p ^ e) b := (hc.pow_right e).symm
      exact_mod_cast this.isCoprime
    exact hcop_z.dvd_of_dvd_mul_right ⟨a, hmul_z⟩
  · exact padicGe_int

private lemma padicGe_div_nat {p e1 e2 k : ℕ} {q : ℚ} (hp : Nat.Prime p) (hk : 0 < k)
    (h : padicGe p e1 q) (hle : e2 + padicValNat p k ≤ e1) :
    padicGe p e2 (q / (k : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p k
  have hpow_dvd : p ^ v ∣ k := pow_padicValNat_dvd
  set c := k / p ^ v
  have hk_eq : k = p ^ v * c := (Nat.mul_div_cancel' hpow_dvd).symm
  have hc_cop : Nat.Coprime c p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hpow_succ : p ^ (v + 1) ∣ k := by
      rw [hk_eq, pow_succ]
      rcases hd with ⟨w, hw⟩
      exact ⟨w, by rw [hw]; ring⟩
    have hv_ge : v + 1 ≤ padicValNat p k :=
      (padicValNat_dvd_iff_le (Nat.ne_of_gt hk)).mp hpow_succ
    omega
  rcases h with ⟨a, b, hb_cop, hq⟩
  refine ⟨a * (p : ℤ) ^ (e1 - (e2 + v)), b * c, hb_cop.mul_left hc_cop, ?_⟩
  rw [hq, hk_eq]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  push_cast
  have hpe : (p : ℚ) ^ e1 = (p : ℚ) ^ e2 * (p : ℚ) ^ v * (p : ℚ) ^ (e1 - (e2 + v)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle]
  rw [hpe]
  field_simp [hp0]

private lemma padicGe_of_mul_coprime {p e c : ℕ} {q : ℚ} (hp : Nat.Prime p)
    (hc : Nat.Coprime c p) (h : padicGe p e ((c : ℚ) * q)) : padicGe p e q := by
  rcases h with ⟨a, b, hb, hq⟩
  have hc0 : c ≠ 0 := by intro h0; subst h0; simp [Nat.coprime_zero_left] at hc; exact hp.ne_one hc
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  refine ⟨a, b * c, hb.mul_left hc, ?_⟩
  have : q = ((c : ℚ) * q) / (c : ℚ) := by field_simp [hcq]
  rw [this, hq]
  push_cast
  field_simp [hcq]

private lemma padicValNat_lt_self {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    padicValNat p k < k := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow : p ^ padicValNat p k ≤ k := Nat.le_of_dvd hk pow_padicValNat_dvd
  have hlt : padicValNat p k < 2 ^ padicValNat p k := Nat.lt_two_pow_self
  have h2p : 2 ^ padicValNat p k ≤ p ^ padicValNat p k := Nat.pow_le_pow_left hp.two_le _
  omega

private lemma padicValNat_factorial_bound {p m : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    4 * padicValNat p m.factorial ≤ m := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ : ∃ b, Nat.log p m < b := ⟨Nat.log p m + 1, Nat.lt_succ_self _⟩
  rw [padicValNat_factorial hb]
  have hstep : ∀ k : ℕ, (p - 1) * ∑ i ∈ Finset.Ico 1 (k + 1), m / p ^ i + m / p ^ k ≤ m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), mul_add]
      have hdiv : p * (m / p ^ (k + 1)) ≤ m / p ^ k := by
        rw [Nat.le_div_iff_mul_le (pow_pos hp.pos k)]
        calc p * (m / p ^ (k + 1)) * p ^ k = (m / p ^ (k + 1)) * p ^ (k + 1) := by rw [pow_succ']; ring
          _ ≤ m := Nat.div_mul_le_self m (p ^ (k + 1))
      have hsub : (p - 1) * (m / p ^ (k + 1)) + m / p ^ (k + 1) = p * (m / p ^ (k + 1)) := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ p)
        calc (p - 1) * (m / p ^ (k + 1)) + m / p ^ (k + 1)
            = ((p - 1) + 1) * (m / p ^ (k + 1)) := by ring
          _ = p * (m / p ^ (k + 1)) := by rw [this]
      omega
  have hle : (p - 1) * ∑ i ∈ Finset.Ico 1 b, m / p ^ i ≤ m := by
    cases b with
    | zero => simp
    | succ b => exact Nat.le_of_add_right_le (hstep b)
  have hp4 : 4 ≤ p - 1 := by omega
  nlinarith

-- ============================================================
-- Part 3B: Wolstenholme's theorem (p >= 5)
-- ============================================================

private lemma wolstenholme_padicGe (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    padicGe p 2 (∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (t : ℚ)) := by
  have hcop2 : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega) h; omega)).symm
  apply padicGe_of_mul_coprime hp hcop2
  -- 2 * ∑ 1/t = p * ∑ 1 / (t * (p - t))
  have hpair : (2 : ℚ) * ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (t : ℚ) =
      (p : ℚ) * ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) := by
    have hrev : ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (t : ℚ) =
        ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((p - t : ℕ) : ℚ) := by
      refine Finset.sum_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro t1 ht1 t2 ht2 h; simp only [Finset.mem_Icc] at ht1 ht2; omega
      · intro t ht; refine ⟨p - t, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at ht ⊢; omega)
      · intro t ht; simp only [Finset.mem_Icc] at ht; rw [Nat.sub_sub_self (by omega)]
    have h2 : (2 : ℚ) * ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (t : ℚ) =
        ∑ t ∈ Finset.Icc 1 (p - 1), ((1 : ℚ) / (t : ℚ) + (1 : ℚ) / ((p - t : ℕ) : ℚ)) := by
      rw [two_mul, Finset.sum_add_distrib]
      conv_lhs => rhs; rw [hrev]
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    simp only [Finset.mem_Icc] at ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpt0 : ((p - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : (t : ℚ) + ((p - t : ℕ) : ℚ) = (p : ℚ) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
    push_cast
    field_simp [ht0, hpt0]
    linarith
  rw [show ((2 : ℕ) : ℚ) = (2 : ℚ) by norm_num, hpair]
  have hp1 : padicGe p 1 (p : ℚ) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
  have hsum1 : padicGe p 1 (∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ)) := by
    set B : ℕ := ∏ t ∈ Finset.Icc 1 (p - 1), (t * (p - t))
    have hB_cop : Nat.Coprime B p := by
      refine Nat.coprime_prod_left_iff.mpr (fun t ht => ?_)
      simp only [Finset.mem_Icc] at ht
      have h1 : Nat.Coprime t p :=
        (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
      have h2 : Nat.Coprime (p - t) p :=
        (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
      exact h1.mul_left h2
    have hB_ne : (B : ℚ) ≠ 0 := by
      have : B ≠ 0 := by intro h; rw [h, Nat.coprime_zero_left] at hB_cop; exact hp.ne_one hB_cop
      exact Nat.cast_ne_zero.mpr this
    set A : ℕ := ∑ t ∈ Finset.Icc 1 (p - 1), B / (t * (p - t))
    have hAB : ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) = (A : ℚ) / (B : ℚ) := by
      rw [eq_div_iff hB_ne, Finset.sum_mul, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have hd : t * (p - t) ∣ B := Finset.dvd_prod_of_mem _ ht
      simp only [Finset.mem_Icc] at ht
      have htn : ((t * (p - t) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      rw [one_div_mul_eq_div, div_eq_iff htn, ← Nat.cast_mul, Nat.div_mul_cancel hd]
    have hA_dvd : p ∣ A := by
      rw [← pow_one p, ← ZMod.natCast_eq_zero_iff]
      have : Fact p.Prime := ⟨hp⟩
      have hunit1 := unit_inv_sq_sum_eq_zero p 1 hp hp5 le_rfl
      have hAz : (A : ZMod (p ^ 1)) = -(B : ZMod (p ^ 1)) *
          ∑ t ∈ (Finset.range (p ^ 1)).filter (fun u => ¬ p ∣ u), ((t : ZMod (p ^ 1))⁻¹) ^ 2 := by
        have hfilt : (Finset.range (p ^ 1)).filter (fun u => ¬ p ∣ u) = Finset.Icc 1 (p - 1) := by
          rw [pow_one]
          ext u
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          constructor
          · rintro ⟨hu, hnd⟩
            have hu0 : u ≠ 0 := by intro h0; subst h0; exact hnd (dvd_zero p)
            omega
          · rintro ⟨h1, h2⟩
            refine ⟨by omega, fun hd => by have := Nat.le_of_dvd (by omega) hd; omega⟩
        rw [hfilt]
        simp only [A, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t ht => ?_)
        have hd : t * (p - t) ∣ B := Finset.dvd_prod_of_mem _ ht
        simp only [Finset.mem_Icc] at ht
        have ht_cop : Nat.Coprime t (p ^ 1) := by
          rw [pow_one]
          exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega) h; omega)).symm
        have ht_u : IsUnit (t : ZMod (p ^ 1)) := (ZMod.isUnit_iff_coprime t (p ^ 1)).mpr ht_cop
        have hpt_eq : ((p - t : ℕ) : ZMod (p ^ 1)) = -(t : ZMod (p ^ 1)) := by
          have : ((p - t : ℕ) : ZMod (p ^ 1)) + (t : ZMod (p ^ 1)) = 0 := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]; exact (ZMod.natCast_eq_zero_iff p (p ^ 1)).mpr (by simp)
          exact eq_neg_of_add_eq_zero_left this
        have hdiv_z : ((B / (t * (p - t)) : ℕ) : ZMod (p ^ 1)) * ((t * (p - t) : ℕ) : ZMod (p ^ 1)) =
            (B : ZMod (p ^ 1)) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel hd]
        rw [Nat.cast_mul, hpt_eq] at hdiv_z
        have hsq_u : IsUnit ((t : ZMod (p ^ 1)) ^ 2) := ht_u.pow 2
        apply hsq_u.mul_right_cancel
        calc ((B / (t * (p - t)) : ℕ) : ZMod (p ^ 1)) * (t : ZMod (p ^ 1)) ^ 2
            = -(((B / (t * (p - t)) : ℕ) : ZMod (p ^ 1)) * ((t : ZMod (p ^ 1)) * -(t : ZMod (p ^ 1)))) := by ring
          _ = -(B : ZMod (p ^ 1)) := by rw [hdiv_z]
          _ = -(B : ZMod (p ^ 1)) * (((t : ZMod (p ^ 1))⁻¹ * (t : ZMod (p ^ 1))) ^ 2) := by
              rw [ZMod.inv_mul_of_unit _ ht_u, one_pow, mul_one]
          _ = -(B : ZMod (p ^ 1)) * (t : ZMod (p ^ 1))⁻¹ ^ 2 * (t : ZMod (p ^ 1)) ^ 2 := by ring
      rw [hAz, hunit1, mul_zero]
    rcases hA_dvd with ⟨a, ha⟩
    refine ⟨a, B, hB_cop, ?_⟩
    rw [hAB, ha]
    push_cast; ring
  have hres := padicGe_mul hp1 hsum1
  simpa using hres

private lemma wolstenholme_half_sum (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    padicGe p 3 ((p : ℚ) ^ 2 *
      ∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ)) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hhalf : (p : ℚ) * ∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) =
      ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (t : ℚ) := by
    set h := (p - 1) / 2
    have hp_eq : p - 1 = h + h := by omega
    have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hrev : ∑ t ∈ Finset.Icc (h + 1) (p - 1), (1 : ℚ) / (t : ℚ) =
        ∑ t ∈ Finset.Icc 1 h, (1 : ℚ) / ((p - t : ℕ) : ℚ) := by
      symm
      refine Finset.sum_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro t1 ht1 t2 ht2 heq; simp only [Finset.mem_Icc] at ht1 ht2; omega
      · intro t ht; refine ⟨p - t, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at ht ⊢; omega)
      · intro t _; rfl
    rw [hrev, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    simp only [Finset.mem_Icc] at ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpt0 : ((p - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : (t : ℚ) + ((p - t : ℕ) : ℚ) = (p : ℚ) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
    push_cast
    field_simp [ht0, hpt0]
    linarith
  have h1 : (p : ℚ) ^ 2 * ∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) =
      (p : ℚ) * ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (t : ℚ) := by
    rw [← hhalf]; ring
  rw [h1]
  have hp1 : padicGe p 1 (p : ℚ) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
  have hres := padicGe_mul hp1 (wolstenholme_padicGe p hp hp5)
  simpa using hres

-- ============================================================
-- Part 3C: Odd Faulhaber polynomials for ∑ (m * (m + 1)) ^ k
-- ============================================================

private noncomputable def fallingPoly (r : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℤ))

private lemma fallingPoly_monic (r : ℕ) : (fallingPoly r).Monic := by
  unfold fallingPoly
  refine Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)

private lemma fallingPoly_natDegree (r : ℕ) : (fallingPoly r).natDegree = r := by
  unfold fallingPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
  have : ∀ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℤ)).natDegree = 1 :=
    fun i _ => Polynomial.natDegree_X_sub_C (i : ℤ)
  rw [Finset.sum_congr rfl this]
  simp

private lemma fallingPoly_eval_zero (r : ℕ) (hr : 1 ≤ r) : (fallingPoly r).eval 0 = 0 := by
  unfold fallingPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < r)) ?_
  simp

private lemma fallingPoly_diff (r : ℕ) :
    (fallingPoly (r + 1)).comp (Polynomial.X + 1) - fallingPoly (r + 1) =
      Polynomial.C ((r + 1 : ℕ) : ℤ) * fallingPoly r := by
  unfold fallingPoly
  rw [Polynomial.prod_comp]
  have hcomp : ∏ i ∈ Finset.range (r + 1), (Polynomial.X - Polynomial.C (i : ℤ)).comp (Polynomial.X + 1) =
      (Polynomial.X + 1) * ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℤ)) := by
    rw [Finset.prod_range_succ']
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_zero, map_zero, sub_zero]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
    ring
  rw [hcomp, Finset.prod_range_succ]
  simp only [Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
  ring

private lemma poly_in_falling_basis :
    ∀ (d : ℕ) (f : Polynomial ℤ), f.natDegree ≤ d →
      ∃ c : ℕ → ℤ, f = ∑ r ∈ Finset.range (d + 1), Polynomial.C (c r) * fallingPoly r := by
  intro d
  induction d with
  | zero =>
    intro f hf
    refine ⟨fun _ => f.coeff 0, ?_⟩
    rw [Finset.sum_range_one]
    simp only [fallingPoly, Finset.range_zero, Finset.prod_empty, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)
  | succ d ih =>
    intro f hf
    set a := f.coeff (d + 1)
    set g := f - Polynomial.C a * fallingPoly (d + 1)
    have hg_deg : g.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun m hm => ?_)
      simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hmd : m = d + 1
      · subst hmd
        have hlc : (fallingPoly (d + 1)).coeff (d + 1) = 1 := by
          have hd := fallingPoly_natDegree (d + 1)
          have hm := (fallingPoly_monic (d + 1)).leadingCoeff
          rw [Polynomial.leadingCoeff, hd] at hm
          exact hm
        rw [hlc, mul_one, sub_self]
      · have hmgt : d + 1 < m := by omega
        have hf0 : f.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hfp0 : (fallingPoly (d + 1)).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [fallingPoly_natDegree]; omega)
        rw [hf0, hfp0, mul_zero, sub_zero]
    rcases ih g hg_deg with ⟨c, hc⟩
    refine ⟨fun r => if r = d + 1 then a else c r, ?_⟩
    rw [Finset.sum_range_succ]
    have hsum_eq : ∑ r ∈ Finset.range (d + 1), Polynomial.C (if r = d + 1 then a else c r) * fallingPoly r =
        ∑ r ∈ Finset.range (d + 1), Polynomial.C (c r) * fallingPoly r := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      rw [Finset.mem_range] at hr
      simp [Nat.ne_of_lt hr]
    rw [hsum_eq, ← hc]
    simp only [ite_true, g]
    ring

private lemma odd_pow_sub_dvd (j : ℕ) (a b : ℤ) :
    a * b * (a + b) ∣ ((a + b) ^ (2 * j + 1) - a ^ (2 * j + 1) - b ^ (2 * j + 1)) := by
  cases j with
  | zero => simp
  | succ j =>
    set n := 2 * (j + 1) + 1
    have hbin : (a + b) ^ n - a ^ n - b ^ n =
        a * b * ∑ i ∈ Finset.Icc 1 (n - 1), (Nat.choose n i : ℤ) * a ^ (i - 1) * b ^ (n - 1 - i) := by
      rw [add_pow]
      have hsplit : Finset.range (n + 1) = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0_notin : (0 : ℕ) ∉ insert n (Finset.Icc 1 (n - 1)) := by simp [n]
      have hn_notin : n ∉ Finset.Icc 1 (n - 1) := by simp [n]
      rw [hsplit, Finset.sum_insert h0_notin, Finset.sum_insert hn_notin]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.choose_self, Nat.sub_self, Nat.sub_zero]
      rw [Finset.mul_sum]
      have hsub : b ^ n + (a ^ n + ∑ x ∈ Finset.Icc 1 (n - 1), a ^ x * b ^ (n - x) * ↑(n.choose x)) -
          a ^ n - b ^ n = ∑ x ∈ Finset.Icc 1 (n - 1), a ^ x * b ^ (n - x) * ↑(n.choose x) := by ring
      rw [hsub]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [Finset.mem_Icc] at hi
      have h1 : a ^ i = a * a ^ (i - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hi.1, pow_succ']
      have h2 : b ^ (n - i) = b * b ^ (n - 1 - i) := by
        have : n - i = (n - 1 - i) + 1 := by omega
        rw [this, pow_succ']
      rw [h1, h2]; ring
    rw [hbin]
    apply mul_dvd_mul_left
    -- Show (a + b) ∣ ∑ i ∈ Icc 1 (n - 1), C(n, i) * a^(i - 1) * b^(n - 1 - i)
    have hmod : a ≡ -b [ZMOD (a + b)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
    have hsum_mod : (∑ i ∈ Finset.Icc 1 (n - 1), (Nat.choose n i : ℤ) * a ^ (i - 1) * b ^ (n - 1 - i)) ≡
        (∑ i ∈ Finset.Icc 1 (n - 1), (Nat.choose n i : ℤ) * (-b) ^ (i - 1) * b ^ (n - 1 - i)) [ZMOD (a + b)] := by
      refine Int.ModEq.sum (fun i _ => ?_)
      exact ((Int.ModEq.refl _).mul (hmod.pow (i - 1))).mul (Int.ModEq.refl _)
    have hrhs_zero : ∑ i ∈ Finset.Icc 1 (n - 1), (Nat.choose n i : ℤ) * (-b) ^ (i - 1) * b ^ (n - 1 - i) = 0 := by
      have hterm : ∀ i ∈ Finset.Icc 1 (n - 1),
          (Nat.choose n i : ℤ) * (-b) ^ (i - 1) * b ^ (n - 1 - i) =
          b ^ (n - 2) * ((Nat.choose n i : ℤ) * (-1 : ℤ) ^ (i - 1)) := by
        intro i hi
        simp only [Finset.mem_Icc] at hi
        rw [neg_eq_neg_one_mul, mul_pow]
        have hexp : (i - 1) + (n - 1 - i) = n - 2 := by omega
        calc (Nat.choose n i : ℤ) * ((-1 : ℤ) ^ (i - 1) * b ^ (i - 1)) * b ^ (n - 1 - i)
            = (b ^ (i - 1) * b ^ (n - 1 - i)) * ((Nat.choose n i : ℤ) * (-1 : ℤ) ^ (i - 1)) := by ring
          _ = b ^ (n - 2) * ((Nat.choose n i : ℤ) * (-1 : ℤ) ^ (i - 1)) := by rw [← pow_add, hexp]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have halt : ∑ i ∈ Finset.Icc 1 (n - 1), (Nat.choose n i : ℤ) * (-1 : ℤ) ^ (i - 1) = 0 := by
        have h0 : ((-1 : ℤ) + 1) ^ n = 0 := by simp [n]
        rw [add_pow] at h0
        have hsplit : Finset.range (n + 1) = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        have h0_notin : (0 : ℕ) ∉ insert n (Finset.Icc 1 (n - 1)) := by simp [n]
        have hn_notin : n ∉ Finset.Icc 1 (n - 1) := by simp [n]
        rw [hsplit, Finset.sum_insert h0_notin, Finset.sum_insert hn_notin] at h0
        simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
          Nat.choose_self] at h0
        have hneg : (-1 : ℤ) ^ n = -1 := by
          simp only [n, pow_succ, pow_mul]; norm_num
        rw [hneg] at h0
        have hsum0 : ∑ i ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ i * (Nat.choose n i : ℤ) = 0 := by linarith
        have hneg_sum : ∑ i ∈ Finset.Icc 1 (n - 1), (Nat.choose n i : ℤ) * (-1 : ℤ) ^ (i - 1) =
            -(∑ i ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ i * (Nat.choose n i : ℤ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          simp only [Finset.mem_Icc] at hi
          have : (-1 : ℤ) ^ i = (-1 : ℤ) * (-1 : ℤ) ^ (i - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hi.1, pow_succ']
          rw [this]; ring
        rw [hneg_sum, hsum0, neg_zero]
      rw [halt, mul_zero]
    rw [hrhs_zero] at hsum_mod
    exact Int.modEq_zero_iff_dvd.mp hsum_mod

private lemma odd_faulhaber_dvd (k : ℕ) (_hk : 1 ≤ k) :
    ∃ R : Polynomial ℤ,
      (∀ n : ℕ, ((R.eval (n : ℤ) : ℤ) : ℚ) =
        ((2 * k + 1).factorial : ℚ) * ∑ m ∈ Finset.range n, ((m * (m + 1) : ℕ) : ℚ) ^ k) ∧
      (∀ a b : ℤ, a * b * (a + b) ∣ (R.eval (a + b) - R.eval a - R.eval b)) := by
  set f : Polynomial ℤ := (Polynomial.X * (Polynomial.X + 1)) ^ k
  have hf_deg : f.natDegree ≤ 2 * k := by
    calc f.natDegree ≤ k * (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ k * 2 := by
          apply Nat.mul_le_mul_left
          calc (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree
              ≤ (Polynomial.X : Polynomial ℤ).natDegree + (Polynomial.X + 1 : Polynomial ℤ).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 1 + 1 := by simp
            _ = 2 := rfl
      _ = 2 * k := mul_comm k 2
  rcases poly_in_falling_basis (2 * k) f hf_deg with ⟨c, hc⟩
  set F := (2 * k + 1).factorial
  set R : Polynomial ℤ :=
    ∑ r ∈ Finset.range (2 * k + 1), Polynomial.C (c r * ((F / (r + 1) : ℕ) : ℤ)) * fallingPoly (r + 1)
  have hR_zero : R.eval 0 = 0 := by
    simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    rw [fallingPoly_eval_zero (r + 1) (by omega), mul_zero]
  have hR_diff : R.comp (Polynomial.X + 1) - R = Polynomial.C (F : ℤ) * f := by
    simp only [R, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, ← Finset.sum_sub_distrib]
    rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    rw [← mul_sub, fallingPoly_diff, ← mul_assoc, ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul]
    have hdvd : r + 1 ∣ F := Nat.dvd_factorial (by omega) (by omega)
    congr 2
    have hmul : ((F / (r + 1) : ℕ) : ℤ) * ((r + 1 : ℕ) : ℤ) = (F : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    calc c r * ↑(F / (r + 1)) * ↑(r + 1) = c r * (↑(F / (r + 1)) * ↑(r + 1)) := by ring
      _ = c r * ↑F := by rw [hmul]
      _ = ↑F * c r := mul_comm _ _
  have hR_eval : ∀ n : ℕ, ((R.eval (n : ℤ) : ℤ) : ℚ) =
      (F : ℚ) * ∑ m ∈ Finset.range n, ((m * (m + 1) : ℕ) : ℚ) ^ k := by
    intro n
    induction n with
    | zero => simp [hR_zero]
    | succ n ih =>
      have hstep : R.eval ((n : ℤ) + 1) - R.eval (n : ℤ) = (F : ℤ) * ((n : ℤ) * ((n : ℤ) + 1)) ^ k := by
        have := congrArg (Polynomial.eval (n : ℤ)) hR_diff
        simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          f, Polynomial.eval_pow] at this
        exact this
      have hstep_q : ((R.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) =
          ((R.eval (n : ℤ) : ℤ) : ℚ) + (F : ℚ) * ((n * (n + 1) : ℕ) : ℚ) ^ k := by
        have hstep_z : R.eval ((n + 1 : ℕ) : ℤ) = R.eval (n : ℤ) + (F : ℤ) * ((n * (n + 1) : ℕ) : ℤ) ^ k := by
          push_cast; linarith
        rw [hstep_z, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast]
      rw [hstep_q, ih, Finset.sum_range_succ, mul_add]; ring
  -- Prove R is odd: Q = R + R.comp (-X) = 0
  have hR_odd : R.comp (-Polynomial.X) = -R := by
    set Q : Polynomial ℤ := R + R.comp (-Polynomial.X)
    have hQ0 : Q.eval 0 = 0 := by simp [Q, hR_zero]
    have hQ_step : Q.comp (Polynomial.X + 1) = Q := by
      have h1 := hR_diff
      have h2 := congrArg (fun P => P.comp (-Polynomial.X - 1)) hR_diff
      simp only [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp] at h2
      have hsimp : (-Polynomial.X - 1 + 1 : Polynomial ℤ) = -Polynomial.X := by ring
      rw [hsimp] at h2
      have hf_sym : f.comp (-Polynomial.X - 1) = f := by
        simp only [f, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.one_comp]
        congr 1; ring
      rw [hf_sym] at h2
      have h3 : R.comp (Polynomial.X + 1) - R = R.comp (-Polynomial.X) - R.comp (-Polynomial.X - 1) := by
        rw [h1, h2]
      have h4 : (-Polynomial.X : Polynomial ℤ).comp (Polynomial.X + 1) = -Polynomial.X - 1 := by
        simp; ring
      simp only [Q, Polynomial.add_comp, Polynomial.comp_assoc, h4]
      linear_combination h3
    have hQ_nat : ∀ n : ℕ, Q.eval (n : ℤ) = 0 := by
      intro n
      induction n with
      | zero => simpa using hQ0
      | succ n ih =>
        have := congrArg (Polynomial.eval (n : ℤ)) hQ_step
        simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at this
        push_cast; rw [this, ih]
    have hQ_zero : Q = 0 := by
      by_contra hne
      have hfin : (Q.roots.toFinset : Finset ℤ).card < (Q.roots.toFinset.card + 1) := Nat.lt_succ_self _
      have hsub : (Finset.range (Q.roots.toFinset.card + 1)).image (fun n : ℕ => (n : ℤ)) ⊆
          Q.roots.toFinset := by
        intro z hz
        simp only [Finset.mem_image, Finset.mem_range] at hz
        rcases hz with ⟨n, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hQ_nat n
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
      omega
    exact eq_neg_of_add_eq_zero_right hQ_zero
  refine ⟨R, hR_eval, fun a b => ?_⟩
  have heven : ∀ m : ℕ, Even m → R.coeff m = 0 := by
    intro m ⟨t, ht⟩
    have h := congrArg (fun P => P.coeff m) hR_odd
    simp only [Polynomial.coeff_neg] at h
    have hneg_coeff : ∀ (P : Polynomial ℤ) (m : ℕ),
        (P.comp (-Polynomial.X)).coeff m = (-1 : ℤ) ^ m * P.coeff m := by
      intro P
      refine Polynomial.induction_on' P ?_ ?_
      · intro p1 p2 ih1 ih2 m
        simp only [Polynomial.add_comp, Polynomial.coeff_add, ih1, ih2]; ring
      · intro d a m
        rw [Polynomial.monomial_comp, neg_eq_neg_one_mul, mul_pow]
        have h1 : Polynomial.C a * ((-1 : Polynomial ℤ) ^ d * Polynomial.X ^ d) =
            Polynomial.monomial d (a * (-1 : ℤ) ^ d) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow,
            Polynomial.C_neg, Polynomial.C_1]; ring
        rw [h1, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
        split_ifs with hdm
        · subst hdm; ring
        · ring
    rw [hneg_coeff R m, ht, ← two_mul, pow_mul] at h
    norm_num at h
    rw [ht, ← two_mul]
    linarith
  have hexpand : ∀ z : ℤ, R.eval z = ∑ i ∈ Finset.range (R.natDegree + 1), R.coeff i * z ^ i := by
    intro z
    rw [Polynomial.eval_eq_sum_range]
  rw [hexpand (a + b), hexpand a, hexpand b, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun i _ => ?_)
  by_cases hi : Even i
  · rw [heven i hi]; simp
  · rw [Nat.not_even_iff_odd] at hi
    rcases hi with ⟨j, rfl⟩
    have : R.coeff (2 * j + 1) * (a + b) ^ (2 * j + 1) - R.coeff (2 * j + 1) * a ^ (2 * j + 1) -
        R.coeff (2 * j + 1) * b ^ (2 * j + 1) =
        R.coeff (2 * j + 1) * ((a + b) ^ (2 * j + 1) - a ^ (2 * j + 1) - b ^ (2 * j + 1)) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right (odd_pow_sub_dvd j a b) _

-- ============================================================
-- Part 3D: Truncated p-adic logarithm on ℚ via Polynomial.derivative
-- ============================================================

private def truncLog (M : ℕ) (u : ℚ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (k - 1) * (u - 1) ^ k / (k : ℚ)

private noncomputable def truncLogPoly (M : ℕ) (q : Polynomial ℚ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Icc 1 M, Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * q ^ k

private lemma truncLogPoly_eval (M : ℕ) (q : Polynomial ℚ) (t : ℚ) :
    (truncLogPoly M q).eval t = truncLog M (1 + q.eval t) := by
  unfold truncLogPoly truncLog
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, add_sub_cancel_left]
  ring

private lemma truncLogPoly_deriv (M : ℕ) (q : Polynomial ℚ) :
    (1 + q) * Polynomial.derivative (truncLogPoly M q) =
      Polynomial.derivative q * (1 - (-q) ^ M) := by
  unfold truncLogPoly
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 M,
      Polynomial.derivative (Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * q ^ k) =
      Polynomial.derivative q * (-q) ^ (k - 1) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hC : Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * Polynomial.C (k : ℚ) =
        Polynomial.C ((-1 : ℚ) ^ (k - 1)) := by
      rw [← Polynomial.C_mul, div_mul_cancel₀ _ hk0]
    have hneg_pow : (-q) ^ (k - 1) = (-1 : Polynomial ℚ) ^ (k - 1) * q ^ (k - 1) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg_pow]
    calc Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (Polynomial.C (k : ℚ) * q ^ (k - 1) * Polynomial.derivative q)
        = (Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * Polynomial.C (k : ℚ)) *
          (q ^ (k - 1) * Polynomial.derivative q) := by ring
      _ = Polynomial.C ((-1 : ℚ) ^ (k - 1)) * (q ^ (k - 1) * Polynomial.derivative q) := by rw [hC]
      _ = Polynomial.derivative q * ((-1 : Polynomial ℚ) ^ (k - 1) * q ^ (k - 1)) := by
          simp only [Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hreindex : ∑ k ∈ Finset.Icc 1 M, (-q) ^ (k - 1) = ∑ j ∈ Finset.range M, (-q) ^ j := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro j hj; refine ⟨j + 1, ?_, by omega⟩; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro k _; rfl
  rw [hreindex]
  have hgeom : (∑ j ∈ Finset.range M, (-q) ^ j) * (1 - (-q)) = 1 - (-q) ^ M := by
    have h := geom_sum_mul (-q) M
    have h1 : (-q) - 1 = -(1 - (-q)) := by ring
    have h2 : (-q) ^ M - 1 = -(1 - (-q) ^ M) := by ring
    rw [h1, h2] at h
    linear_combination -h
  calc (1 + q) * (Polynomial.derivative q * ∑ j ∈ Finset.range M, (-q) ^ j)
      = Polynomial.derivative q * ((∑ j ∈ Finset.range M, (-q) ^ j) * (1 - (-q))) := by ring
    _ = Polynomial.derivative q * (1 - (-q) ^ M) := by rw [hgeom]

private lemma qxy_pow_eq (x y : ℚ) (k : ℕ) :
    (Polynomial.C (x + y) * Polynomial.X + Polynomial.C (x * y) * Polynomial.X ^ 2) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((Nat.choose k j : ℚ) * (x + y) ^ (k - j) * (x * y) ^ j) *
          Polynomial.X ^ (k + j) := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have hexp : (Polynomial.X : Polynomial ℚ) ^ (2 * j) * Polynomial.X ^ (k - j) =
      Polynomial.X ^ (k + j) := by
    rw [← pow_add]; congr 1; omega
  rw [mul_pow, mul_pow, ← pow_mul, ← Polynomial.C_pow, ← Polynomial.C_pow]
  have hC : (Nat.choose k j : Polynomial ℚ) = Polynomial.C (Nat.choose k j : ℚ) := by simp
  rw [hC]
  calc Polynomial.C ((x * y) ^ j) * Polynomial.X ^ (2 * j) *
        (Polynomial.C ((x + y) ^ (k - j)) * Polynomial.X ^ (k - j)) * Polynomial.C (k.choose j : ℚ)
      = (Polynomial.C (k.choose j : ℚ) * Polynomial.C ((x + y) ^ (k - j)) *
          Polynomial.C ((x * y) ^ j)) * (Polynomial.X ^ (2 * j) * Polynomial.X ^ (k - j)) := by ring
    _ = Polynomial.C ((k.choose j : ℚ) * (x + y) ^ (k - j) * (x * y) ^ j) *
        Polynomial.X ^ (k + j) := by rw [← Polynomial.C_mul, ← Polynomial.C_mul, hexp]

private lemma truncLog_add_padicGe {p M : ℕ} {u v : ℚ} (hp : Nat.Prime p)
    (hu : padicGe p 2 (u - 1)) (hv : padicGe p 2 (v - 1)) :
    padicGe p M (truncLog M (u * v) - truncLog M u - truncLog M v) := by
  set x := u - 1
  set y := v - 1
  have hu_eq : u = 1 + x := by simp [x]
  have hv_eq : v = 1 + y := by simp [y]
  set qx : Polynomial ℚ := Polynomial.C x * Polynomial.X
  set qy : Polynomial ℚ := Polynomial.C y * Polynomial.X
  set qxy : Polynomial ℚ := Polynomial.C (x + y) * Polynomial.X + Polynomial.C (x * y) * Polynomial.X ^ 2
  have h1q : 1 + qxy = (1 + qx) * (1 + qy) := by
    simp only [qx, qy, qxy, Polynomial.C_add, Polynomial.C_mul]; ring
  set P : Polynomial ℚ := truncLogPoly M qxy - truncLogPoly M qx - truncLogPoly M qy
  have hPeval : P.eval 1 = truncLog M (u * v) - truncLog M u - truncLog M v := by
    simp only [P, Polynomial.eval_sub, truncLogPoly_eval]
    have hx1 : 1 + qx.eval 1 = u := by simp [qx, hu_eq]
    have hy1 : 1 + qy.eval 1 = v := by simp [qy, hv_eq]
    have hxy1 : 1 + qxy.eval 1 = u * v := by
      have := congrArg (Polynomial.eval (1 : ℚ)) h1q
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul] at this
      rw [this, hx1, hy1]
    rw [hx1, hy1, hxy1]
  -- Show (1 + qx) * (1 + qy) * P' is divisible by X^M
  have hderiv : (1 + qx) * (1 + qy) * Polynomial.derivative P =
      -Polynomial.derivative qxy * (-qxy) ^ M +
      Polynomial.derivative qx * (1 + qy) * (-qx) ^ M +
      Polynomial.derivative qy * (1 + qx) * (-qy) ^ M := by
    have hdP : Polynomial.derivative P =
        Polynomial.derivative (truncLogPoly M qxy) -
        Polynomial.derivative (truncLogPoly M qx) -
        Polynomial.derivative (truncLogPoly M qy) := by
      simp only [P, map_sub]
    have hdqxy : Polynomial.derivative qxy =
        Polynomial.derivative qx * (1 + qy) + (1 + qx) * Polynomial.derivative qy := by
      have := congrArg Polynomial.derivative h1q
      simp only [map_add, Polynomial.derivative_one, zero_add, Polynomial.derivative_mul] at this
      exact this
    have h1 := truncLogPoly_deriv M qxy
    have h2 := truncLogPoly_deriv M qx
    have h3 := truncLogPoly_deriv M qy
    rw [h1q] at h1
    calc (1 + qx) * (1 + qy) * Polynomial.derivative P
        = (1 + qx) * (1 + qy) * Polynomial.derivative (truncLogPoly M qxy) -
          (1 + qy) * ((1 + qx) * Polynomial.derivative (truncLogPoly M qx)) -
          (1 + qx) * ((1 + qy) * Polynomial.derivative (truncLogPoly M qy)) := by rw [hdP]; ring
      _ = Polynomial.derivative qxy * (1 - (-qxy) ^ M) -
          (1 + qy) * (Polynomial.derivative qx * (1 - (-qx) ^ M)) -
          (1 + qx) * (Polynomial.derivative qy * (1 - (-qy) ^ M)) := by rw [h1, h2, h3]
      _ = -Polynomial.derivative qxy * (-qxy) ^ M +
          Polynomial.derivative qx * (1 + qy) * (-qx) ^ M +
          Polynomial.derivative qy * (1 + qx) * (-qy) ^ M := by rw [hdqxy]; ring
  have hXdvd_deriv : (Polynomial.X : Polynomial ℚ) ^ M ∣ ((1 + qx) * (1 + qy) * Polynomial.derivative P) := by
    rw [hderiv]
    have hdx : Polynomial.X ∣ -qx := ⟨-Polynomial.C x, by simp only [qx]; ring⟩
    have hdy : Polynomial.X ∣ -qy := ⟨-Polynomial.C y, by simp only [qy]; ring⟩
    have hdxy : Polynomial.X ∣ -qxy :=
      ⟨-(Polynomial.C (x + y) + Polynomial.C (x * y) * Polynomial.X), by simp [qxy]; ring⟩
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdxy M) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdx M) _))
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdy M) _)
  -- Hence (Polynomial.derivative P).coeff d = 0 for all d < M
  have hP'_zero : ∀ d < M, (Polynomial.derivative P).coeff d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hdM
      have hcoeff0 : (((1 + qx) * (1 + qy)) * Polynomial.derivative P).coeff d = 0 := by
        rcases hXdvd_deriv with ⟨R, hR⟩
        rw [hR, mul_comm, Polynomial.coeff_mul_X_pow']
        simp [Nat.not_le.mpr hdM]
      rw [Polynomial.coeff_mul] at hcoeff0
      rw [Finset.sum_eq_single (0, d)] at hcoeff0
      · have hc0 : ((1 + qx) * (1 + qy)).coeff 0 = 1 := by
          simp [qx, qy]
        rw [hc0, one_mul] at hcoeff0
        exact hcoeff0
      · intro ij hij hne
        rw [HasAntidiagonal.mem_antidiagonal] at hij
        have hj : ij.2 < d := by
          by_contra hge; push Not at hge
          have hi0 : ij.1 = 0 := by omega
          have hjd : ij.2 = d := by omega
          exact hne (Prod.ext hi0 hjd)
        rw [ih ij.2 hj (by omega), mul_zero]
      · intro hnot
        exfalso; apply hnot; rw [HasAntidiagonal.mem_antidiagonal]; simp

  -- Hence P.coeff d = 0 for all d <= M
  have hP_zero : ∀ d ≤ M, P.coeff d = 0 := by
    intro d hd
    cases d with
    | zero =>
      have h0 : P.eval 0 = 0 := by
        simp only [P, Polynomial.eval_sub, truncLogPoly_eval, qx, qy, qxy]
        have htl1 : truncLog M 1 = 0 := by
          unfold truncLog
          refine Finset.sum_eq_zero (fun k hk => ?_)
          simp only [Finset.mem_Icc] at hk
          rw [sub_self, zero_pow (by omega)]; simp
        simp [htl1]
      rwa [← Polynomial.coeff_zero_eq_eval_zero] at h0
    | succ d =>
      have h := hP'_zero d (by omega)
      rw [Polynomial.coeff_derivative] at h
      have hd0 : ((d : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h).resolve_right hd0
  -- For d > M, P.coeff d = (truncLogPoly M qxy).coeff d
  have hdeg_qx : (truncLogPoly M qx).natDegree ≤ M := by
    unfold truncLogPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
    simp only [Finset.mem_Icc] at hk
    calc (Polynomial.C ((-1 : ℚ) ^ (k - 1) / ↑k) * qx ^ k).natDegree
        ≤ (qx ^ k).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ k * qx.natDegree := Polynomial.natDegree_pow_le
      _ ≤ k * 1 := Nat.mul_le_mul_left k (by
          calc qx.natDegree ≤ (Polynomial.X : Polynomial ℚ).natDegree := Polynomial.natDegree_C_mul_le _ _
            _ = 1 := Polynomial.natDegree_X)
      _ ≤ M := by omega
  have hdeg_qy : (truncLogPoly M qy).natDegree ≤ M := by
    unfold truncLogPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
    simp only [Finset.mem_Icc] at hk
    calc (Polynomial.C ((-1 : ℚ) ^ (k - 1) / ↑k) * qy ^ k).natDegree
        ≤ (qy ^ k).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ k * qy.natDegree := Polynomial.natDegree_pow_le
      _ ≤ k * 1 := Nat.mul_le_mul_left k (by
          calc qy.natDegree ≤ (Polynomial.X : Polynomial ℚ).natDegree := Polynomial.natDegree_C_mul_le _ _
            _ = 1 := Polynomial.natDegree_X)
      _ ≤ M := by omega
  rw [← hPeval, Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one]
  refine padicGe_sum hp _ _ (fun d _ => ?_)
  by_cases hd : d ≤ M
  · rw [hP_zero d hd]; exact padicGe_zero p M
  · push Not at hd
    have hcoeff : P.coeff d = (truncLogPoly M qxy).coeff d := by
      simp only [P, Polynomial.coeff_sub]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (truncLogPoly M qx).natDegree < d),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (truncLogPoly M qy).natDegree < d)]
      ring
    rw [hcoeff]
    unfold truncLogPoly
    rw [Polynomial.finsetSum_coeff]
    refine padicGe_sum hp _ _ (fun k hk => ?_)
    simp only [Finset.mem_Icc] at hk
    rw [Polynomial.coeff_C_mul]
    have hqxy_pow : qxy ^ k = ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((Nat.choose k j : ℚ) * (x + y) ^ (k - j) * (x * y) ^ j) *
          Polynomial.X ^ (k + j) := qxy_pow_eq x y k
    rw [hqxy_pow, Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine padicGe_sum hp _ _ (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hkj
    · have hxy_add : padicGe p 2 (x + y) := padicGe_add hu hv hp
      have hxy_mul : padicGe p 4 (x * y) := padicGe_mul hu hv
      have hpow1 : padicGe p ((k - j) * 2) ((x + y) ^ (k - j)) := padicGe_pow hxy_add (k - j)
      have hpow2 : padicGe p (j * 4) ((x * y) ^ j) := padicGe_pow hxy_mul j
      have hprod : padicGe p ((k - j) * 2 + j * 4) ((x + y) ^ (k - j) * (x * y) ^ j) :=
        padicGe_mul hpow1 hpow2
      have hexp_eq : (k - j) * 2 + j * 4 = 2 * d := by omega
      rw [hexp_eq] at hprod
      have hnum : padicGe p (2 * d) ((-1 : ℚ) ^ (k - 1) * ((Nat.choose k j : ℚ) *
          (x + y) ^ (k - j) * (x * y) ^ j)) := by
        have hc : padicGe p 0 ((-1 : ℚ) ^ (k - 1) * (Nat.choose k j : ℚ)) := by
          have : (-1 : ℚ) ^ (k - 1) * (Nat.choose k j : ℚ) =
              ((((-1 : ℤ) ^ (k - 1) * (Nat.choose k j : ℤ)) : ℤ) : ℚ) := by push_cast; rfl
          rw [this]; exact padicGe_int_zero p _
        have hm := padicGe_mul hc hprod
        rw [zero_add] at hm
        convert hm using 1; ring
      have hv_lt : padicValNat p k < k := padicValNat_lt_self hp hk.1
      have hle : M + padicValNat p k ≤ 2 * d := by omega
      have hdiv := padicGe_div_nat hp (by omega : 0 < k) hnum hle
      convert hdiv using 1; ring
    · rw [mul_zero]; exact padicGe_zero p M

private lemma padicGe_mul_sub_one {p e : ℕ} {u v : ℚ} (hp : Nat.Prime p)
    (hu : padicGe p e (u - 1)) (hv : padicGe p e (v - 1)) :
    padicGe p e (u * v - 1) := by
  have hid : u * v - 1 = (u - 1) * (v - 1) + (u - 1) + (v - 1) := by ring
  rw [hid]
  exact padicGe_add (padicGe_add (padicGe_mono (padicGe_mul hu hv) (by omega)) hu hp) hv hp

private lemma padicGe_prod_sub_one {ι : Type*} {p e : ℕ} (hp : Nat.Prime p)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, padicGe p e (f i - 1)) :
    padicGe p e ((∏ i ∈ s, f i) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicGe_zero]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact padicGe_mul_sub_one hp (hf x (Finset.mem_insert_self x s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma truncLog_prod_padicGe {ι : Type*} {p M : ℕ} (hp : Nat.Prime p)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, padicGe p 2 (f i - 1)) :
    padicGe p M (truncLog M (∏ i ∈ s, f i) - ∑ i ∈ s, truncLog M (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, sub_zero, truncLog, sub_self]
    have : ∀ k ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (k - 1) * (0 : ℚ) ^ k / (k : ℚ) = 0 := by
      intro k hk; simp only [Finset.mem_Icc] at hk; rw [zero_pow (by omega)]; simp
    rw [Finset.sum_eq_zero this]
    exact padicGe_zero p M
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hfx : padicGe p 2 (f x - 1) := hf x (Finset.mem_insert_self x s)
    have hfs : padicGe p 2 ((∏ i ∈ s, f i) - 1) :=
      padicGe_prod_sub_one hp s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := truncLog_add_padicGe (M := M) hp hfx hfs
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hid : truncLog M (f x * ∏ i ∈ s, f i) - (truncLog M (f x) + ∑ i ∈ s, truncLog M (f i)) =
        (truncLog M (f x * ∏ i ∈ s, f i) - truncLog M (f x) - truncLog M (∏ i ∈ s, f i)) +
        (truncLog M (∏ i ∈ s, f i) - ∑ i ∈ s, truncLog M (f i)) := by ring
    rw [hid]
    exact padicGe_add hadd hih hp

private lemma padicGe_of_truncLog {p M N : ℕ} {u : ℚ} (hp : Nat.Prime p)
    (hu2 : padicGe p 2 (u - 1)) (hlog : padicGe p N (truncLog M u)) (hNM : N ≤ M) :
    padicGe p N (u - 1) := by
  suffices ∀ d, d ≤ N → padicGe p d (u - 1) from this N le_rfl
  intro d hdN
  induction d with
  | zero => exact padicGe_mono hu2 (by omega)
  | succ d ih =>
    by_cases hd2 : d + 1 ≤ 2
    · exact padicGe_mono hu2 hd2
    · have hd_ge2 : 2 ≤ d := by omega
      have ih' : padicGe p d (u - 1) := ih (by omega)
      have hM1 : 1 ≤ M := by omega
      have hsplit : truncLog M u = (u - 1) +
          ∑ k ∈ Finset.Icc 2 M, (-1 : ℚ) ^ (k - 1) * (u - 1) ^ k / (k : ℚ) := by
        unfold truncLog
        have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp
      have htail : padicGe p (d + 1)
          (∑ k ∈ Finset.Icc 2 M, (-1 : ℚ) ^ (k - 1) * (u - 1) ^ k / (k : ℚ)) := by
        refine padicGe_sum hp _ _ (fun k hk => ?_)
        simp only [Finset.mem_Icc] at hk
        have hpow : padicGe p (k * d) ((u - 1) ^ k) := padicGe_pow ih' k
        have hsign : padicGe p (k * d) ((-1 : ℚ) ^ (k - 1) * (u - 1) ^ k) := by
          have hs : padicGe p 0 ((-1 : ℚ) ^ (k - 1)) := by
            have : (-1 : ℚ) ^ (k - 1) = (((-1 : ℤ) ^ (k - 1) : ℤ) : ℚ) := by push_cast; rfl
            rw [this]; exact padicGe_int_zero p _
          simpa using padicGe_mul hs hpow
        have hv : padicValNat p k < k := padicValNat_lt_self hp (by omega)
        have hle : d + 1 + padicValNat p k ≤ k * d := by
          have h1 : 2 * (k - 1) ≤ (k - 1) * d := by rw [mul_comm 2]; exact Nat.mul_le_mul_left (k - 1) hd_ge2
          have h2 : k * d = d + (k - 1) * d := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.add_mul, one_mul, add_comm]
          omega
        exact padicGe_div_nat hp (by omega : 0 < k) hsign hle
      have hlog_d1 : padicGe p (d + 1) (truncLog M u) := padicGe_mono hlog hdN
      have heq : u - 1 = truncLog M u -
          ∑ k ∈ Finset.Icc 2 M, (-1 : ℚ) ^ (k - 1) * (u - 1) ^ k / (k : ℚ) := by linarith
      rw [heq]
      exact padicGe_sub hlog_d1 htail hp

-- ============================================================
-- Part 3E: Kazandzidis's congruence & s_div_dvd & main theorem
-- ============================================================

private lemma prod_Icc_pair_half (p m : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (∏ t ∈ Finset.Icc 1 (p - 1), ((m * p + t : ℕ) : ℚ)) =
      ((p - 1).factorial : ℚ) *
        ∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
          (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set h := (p - 1) / 2
  have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hfact : ((p - 1).factorial : ℚ) = ∏ t ∈ Finset.Icc 1 h, ((t * (p - t) : ℕ) : ℚ) := by
    rw [← prod_Icc_id_eq_fact (p - 1), Nat.cast_prod, hsplit, Finset.prod_union hdisj]
    have hrev : ∏ t ∈ Finset.Icc (h + 1) (p - 1), (t : ℚ) =
        ∏ t ∈ Finset.Icc 1 h, ((p - t : ℕ) : ℚ) := by
      symm
      refine Finset.prod_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro t1 ht1 t2 ht2 heq; simp only [Finset.mem_Icc] at ht1 ht2; omega
      · intro t ht; refine ⟨p - t, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at ht ⊢; omega)
      · intro t _; rfl
    rw [hrev, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun t _ => by push_cast; rfl)
  change (∏ t ∈ Finset.Icc 1 (p - 1), ((m * p + t : ℕ) : ℚ)) =
    ((p - 1).factorial : ℚ) *
      ∏ t ∈ Finset.Icc 1 h,
        (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ))
  rw [hfact, ← Finset.prod_mul_distrib, hsplit, Finset.prod_union hdisj]
  have hrev2 : ∏ t ∈ Finset.Icc (h + 1) (p - 1), ((m * p + t : ℕ) : ℚ) =
      ∏ t ∈ Finset.Icc 1 h, ((m * p + (p - t) : ℕ) : ℚ) := by
    symm
    refine Finset.prod_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t1 ht1 t2 ht2 heq; simp only [Finset.mem_Icc] at ht1 ht2; omega
    · intro t ht; refine ⟨p - t, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at ht ⊢; omega)
    · intro t _; rfl
  rw [hrev2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun t ht => ?_)
  simp only [Finset.mem_Icc] at ht
  have htn : ((t * (p - t) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hpt : ((p - t : ℕ) : ℚ) = (p : ℚ) - (t : ℚ) := by
    rw [Nat.cast_sub (by omega)]
  rw [mul_add, mul_one, mul_div_cancel₀ _ htn]
  push_cast
  rw [hpt]
  ring

private lemma choose_mul_p_ratio (p a b : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    let H : ℕ → ℚ := fun n =>
      ∏ m ∈ Finset.range n, ∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ))
    (Nat.choose ((a + b) * p) (b * p) : ℚ) * H b =
      (Nat.choose (a + b) b : ℚ) * (H (a + b) / H a) := by
  intro H
  have hH_pos : ∀ n, 0 < H n := by
    intro n
    refine Finset.prod_pos (fun m _ => Finset.prod_pos (fun t ht => ?_))
    simp only [Finset.mem_Icc] at ht
    have hden : (0 : ℚ) < ((t * (p - t) : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hnum : (0 : ℚ) ≤ (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ) := by
      positivity
    linarith
  have hHa_ne : H a ≠ 0 := ne_of_gt (hH_pos a)
  -- Express ∏_{u=1}^{b*p} (a*p + u) and (b*p)! via H
  have hsplit_prod : ∀ (M K : ℕ),
      (∏ u ∈ Finset.Icc 1 (K * p), ((M * p + u : ℕ) : ℚ)) =
        (p : ℚ) ^ K * (∏ i ∈ Finset.Icc 1 K, ((M + i : ℕ) : ℚ)) *
        ((p - 1).factorial : ℚ) ^ K * (H (M + K) / H M) := by
    intro M K
    have hsplit := prod_Icc_split_dvd p K 0 hp.pos hp.pos (fun u => M * p + u)
    simp only [add_zero] at hsplit
    have hcast := congrArg (fun x : ℕ => (x : ℚ)) hsplit
    simp only [Nat.cast_mul, Nat.cast_prod] at hcast
    rw [hcast]
    have h1 : ∏ i ∈ Finset.Icc 1 K, ((M * p + i * p : ℕ) : ℚ) =
        (p : ℚ) ^ K * ∏ i ∈ Finset.Icc 1 K, ((M + i : ℕ) : ℚ) := by
      have : ∀ i ∈ Finset.Icc 1 K, ((M * p + i * p : ℕ) : ℚ) = (p : ℚ) * ((M + i : ℕ) : ℚ) := by
        intro i _; push_cast; ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      simp
    have h2 : ∏ u ∈ (Finset.Icc 1 (K * p)).filter (fun u => ¬ p ∣ u), ((M * p + u : ℕ) : ℚ) =
        ((p - 1).factorial : ℚ) ^ K * (H (M + K) / H M) := by
      have hH_quot : H (M + K) / H M =
          ∏ k ∈ Finset.range K, ∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
            (1 + (p : ℚ) ^ 2 * (((M + k) * (M + k + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)) := by
        rw [div_eq_iff (ne_of_gt (hH_pos M))]
        simp only [H]
        rw [Finset.prod_range_add, mul_comm]
      have hconst : ((p - 1).factorial : ℚ) ^ K = ∏ _k ∈ Finset.range K, ((p - 1).factorial : ℚ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hH_quot, hconst, ← Finset.prod_mul_distrib]
      have hpair : ∀ k ∈ Finset.range K,
          ((p - 1).factorial : ℚ) *
            ∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
              (1 + (p : ℚ) ^ 2 * (((M + k) * (M + k + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)) =
          ∏ t ∈ Finset.Icc 1 (p - 1), (((M + k) * p + t : ℕ) : ℚ) := by
        intro k _
        exact (prod_Icc_pair_half p (M + k) hp hp5).symm
      rw [Finset.prod_congr rfl hpair, ← Finset.prod_product']
      symm
      refine Finset.prod_bij (fun kt _ => kt.1 * p + kt.2) ?_ ?_ ?_ ?_
      · intro ⟨k, t⟩ hkt
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc, Finset.mem_filter] at hkt ⊢
        refine ⟨⟨by nlinarith, ?_⟩, ?_⟩
        · have h1 : (k + 1) * p ≤ K * p := Nat.mul_le_mul_right p hkt.1
          have h2 : t ≤ p := by omega
          nlinarith
        · intro hd
          have htd := (Nat.dvd_add_right (dvd_mul_left p k)).mp hd
          have := Nat.le_of_dvd (by omega) htd; omega
      · intro ⟨k1, t1⟩ h1 ⟨k2, t2⟩ h2 heq
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at h1 h2
        have hk : k1 = k2 := by
          have d1 : (k1 * p + t1) / p = k1 := by
            rw [mul_comm k1 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
          have d2 : (k2 * p + t2) / p = k2 := by
            rw [mul_comm k2 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
          rw [← d1, ← d2, heq]
        subst hk
        have ht : t1 = t2 := Nat.add_left_cancel heq
        subst ht; rfl
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_Icc] at hu
        have hmod_pos : 1 ≤ u % p := by
          by_contra h0; push Not at h0
          have h0' : u % p = 0 := by omega
          exact hu.2 (Nat.dvd_of_mod_eq_zero h0')
        refine ⟨(u / p, u % p), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
          refine ⟨?_, hmod_pos, by have := Nat.mod_lt u hp.pos; omega⟩
          rw [Nat.div_lt_iff_lt_mul hp.pos]
          by_contra hge; push Not at hge
          have heq : u = K * p := by omega
          exact hu.2 (by rw [heq]; exact dvd_mul_left p K)
        · rw [mul_comm]; exact Nat.div_add_mod u p
      · intro ⟨k, t⟩ _
        congr 1; ring
    rw [h1, h2]; ring
  have hnum := hsplit_prod a b
  have hden := hsplit_prod 0 b
  simp only [zero_mul, zero_add] at hden
  have hH0 : H 0 = 1 := by simp [H]
  rw [hH0, div_one] at hden
  have hnum_lhs : ∏ u ∈ Finset.Icc 1 (b * p), ((a * p + u : ℕ) : ℚ) =
      (Nat.choose ((a + b) * p) (b * p) : ℚ) * ((b * p).factorial : ℚ) := by
    have := prod_Icc_add_eq_choose_mul_fact (a * p) (b * p)
    have h1 : a * p + b * p = (a + b) * p := by ring
    rw [h1] at this
    exact_mod_cast this
  have hden_lhs : ∏ u ∈ Finset.Icc 1 (b * p), (u : ℚ) = ((b * p).factorial : ℚ) := by
    rw [← Nat.cast_prod, prod_Icc_id_eq_fact]
  have hnum_mid : ∏ i ∈ Finset.Icc 1 b, ((a + i : ℕ) : ℚ) =
      (Nat.choose (a + b) b : ℚ) * (b.factorial : ℚ) := by
    exact_mod_cast prod_Icc_add_eq_choose_mul_fact a b
  have hden_mid : ∏ i ∈ Finset.Icc 1 b, (i : ℚ) = (b.factorial : ℚ) := by
    rw [← Nat.cast_prod, prod_Icc_id_eq_fact]
  rw [hnum_lhs, hnum_mid] at hnum
  rw [hden_lhs, hden_mid] at hden
  have hC_ne : (p : ℚ) ^ b * (b.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ b ≠ 0 := by
    positivity
  apply mul_right_cancel₀ hC_ne
  calc (Nat.choose ((a + b) * p) (b * p) : ℚ) * H b *
        ((p : ℚ) ^ b * (b.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ b)
      = (Nat.choose ((a + b) * p) (b * p) : ℚ) *
        ((p : ℚ) ^ b * (b.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ b * H b) := by ring
    _ = (Nat.choose ((a + b) * p) (b * p) : ℚ) * ((b * p).factorial : ℚ) := by rw [← hden]
    _ = (p : ℚ) ^ b * ((Nat.choose (a + b) b : ℚ) * (b.factorial : ℚ)) *
        ((p - 1).factorial : ℚ) ^ b * (H (a + b) / H a) := hnum
    _ = (Nat.choose (a + b) b : ℚ) * (H (a + b) / H a) *
        ((p : ℚ) ^ b * (b.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ b) := by ring

private lemma kazandzidis_dvd (p a b : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    ((p : ℤ) ^ (3 + padicValNat p a + padicValNat p b + padicValNat p (a + b))) ∣
      ((Nat.choose ((a + b) * p) (b * p) : ℤ) - (Nat.choose (a + b) b : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set N := 3 + padicValNat p a + padicValNat p b + padicValNat p (a + b)
  set H : ℕ → ℚ := fun n =>
    ∏ m ∈ Finset.range n, ∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
      (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ))
  have hfactor_ge2 : ∀ (m t : ℕ), t ∈ Finset.Icc 1 ((p - 1) / 2) →
      padicGe p 2 ((1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)) - 1) := by
    intro m t ht
    rw [add_sub_cancel_left]
    simp only [Finset.mem_Icc] at ht
    have hcop : Nat.Coprime (t * (p - t)) p := by
      have h1 : Nat.Coprime t p :=
        (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
      have h2 : Nat.Coprime (p - t) p :=
        (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
      exact h1.mul_left h2
    exact ⟨((m * (m + 1) : ℕ) : ℤ), t * (p - t), hcop, by push_cast; rfl⟩
  have hH_ge2 : ∀ n, padicGe p 2 (H n - 1) := by
    intro n
    refine padicGe_prod_sub_one hp _ _ (fun m _ => ?_)
    exact padicGe_prod_sub_one hp _ _ (fun t ht => hfactor_ge2 m t ht)
  -- Express R = C((a+b)p, bp) / C(a+b, b) = H(a+b) / (H a * H b)
  set R : ℚ := (Nat.choose ((a + b) * p) (b * p) : ℚ) / (Nat.choose (a + b) b : ℚ)
  have hC_pos : 0 < Nat.choose (a + b) b := Nat.choose_pos (by omega)
  have hC_ne : (Nat.choose (a + b) b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hC_pos)
  have hH_pos : ∀ n, 0 < H n := by
    intro n
    refine Finset.prod_pos (fun m _ => Finset.prod_pos (fun t ht => ?_))
    simp only [Finset.mem_Icc] at ht
    have hden : (0 : ℚ) < ((t * (p - t) : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hnum : (0 : ℚ) ≤ (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ) := by positivity
    linarith
  have hR_eq : R * (H a * H b) = H (a + b) := by
    have h := choose_mul_p_ratio p a b hp hp5
    have hHa_ne : H a ≠ 0 := ne_of_gt (hH_pos a)
    simp only [R]
    field_simp [hC_ne, hHa_ne] at h ⊢
    linarith
  have hR_ge2 : padicGe p 2 (R - 1) := by
    have hHab := hH_ge2 (a + b)
    have hHaHb := padicGe_mul_sub_one hp (hH_ge2 a) (hH_ge2 b)
    -- (R - 1) * (H a * H b) = (H (a + b) - 1) - (H a * H b - 1)
    have hprod_ge2 : padicGe p 2 ((R - 1) * (H a * H b)) := by
      have hid : (R - 1) * (H a * H b) = (H (a + b) - 1) - (H a * H b - 1) := by linarith
      rw [hid]
      exact padicGe_sub hHab hHaHb hp
    -- H a * H b = 1 + p^2 * a' / b' has numerator coprime to p!
    rcases hHaHb with ⟨a', b', hb'_cop, hHaHb_eq⟩
    have hb'_ne : (b' : ℚ) ≠ 0 := by
      have : b' ≠ 0 := by intro h0; rw [h0, Nat.coprime_zero_left] at hb'_cop; exact hp.ne_one hb'_cop
      exact Nat.cast_ne_zero.mpr this
    have hHaHb_val : H a * H b = ((b' : ℤ) + (p : ℤ) ^ 2 * a' : ℚ) / (b' : ℚ) := by
      have : H a * H b = 1 + (H a * H b - 1) := by ring
      rw [this, hHaHb_eq]
      push_cast; field_simp [hb'_ne]
    -- Wait: (b' + p^2 * a') is positive because H a * H b > 0 and b' > 0
    have hnum_pos : (0 : ℤ) < (b' : ℤ) + (p : ℤ) ^ 2 * a' := by
      have hpos_q : (0 : ℚ) < ((b' : ℤ) + (p : ℤ) ^ 2 * a' : ℚ) := by
        have h1 : (0 : ℚ) < H a * H b := mul_pos (hH_pos a) (hH_pos b)
        have h2 : (0 : ℚ) < (b' : ℚ) := Nat.cast_pos.mpr (by
          by_contra h0; push Not at h0
          have : b' = 0 := by omega
          rw [this, Nat.coprime_zero_left] at hb'_cop; exact hp.ne_one hb'_cop)
        rw [hHaHb_val, lt_div_iff₀ h2] at h1
        simpa using h1
      exact_mod_cast hpos_q
    set c : ℕ := ((b' : ℤ) + (p : ℤ) ^ 2 * a').toNat
    have hc_eq : (c : ℤ) = (b' : ℤ) + (p : ℤ) ^ 2 * a' := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    have hc_cop : Nat.Coprime c p := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro hd
      have hdz : (p : ℤ) ∣ (c : ℤ) := Int.ofNat_dvd.mpr hd
      rw [hc_eq] at hdz
      have hp2 : (p : ℤ) ∣ (p : ℤ) ^ 2 * a' := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      have hdb : (p : ℤ) ∣ (b' : ℤ) := (Int.dvd_add_left hp2).mp hdz
      have hdb_nat : p ∣ b' := Int.ofNat_dvd.mp hdb
      exact hp.ne_one (Nat.eq_one_of_dvd_one (hb'_cop.gcd_eq_one ▸ Nat.dvd_gcd hdb_nat (dvd_refl p)))
    have hmul_b' : padicGe p 2 ((c : ℚ) * (R - 1)) := by
      have h1 : (c : ℚ) * (R - 1) = ((R - 1) * (H a * H b)) * (b' : ℚ) := by
        rw [hHaHb_val]
        have hc_q : (c : ℚ) = ((b' : ℤ) + (p : ℤ) ^ 2 * a' : ℚ) := by exact_mod_cast hc_eq
        rw [hc_q]; field_simp [hb'_ne]
      rw [h1]
      have hb'_ge0 : padicGe p 0 (b' : ℚ) := padicGe_int_zero p b'
      simpa using padicGe_mul hprod_ge2 hb'_ge0
    exact padicGe_of_mul_coprime hp hc_cop hmul_b'
  -- Compute truncLog N (H n) mod p^N
  let S : ℕ → ℚ := fun k =>
    ∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) ^ k
  let Psum : ℕ → ℕ → ℚ := fun k n =>
    ∑ m ∈ Finset.range n, ((m * (m + 1) : ℕ) : ℚ) ^ k
  have hlogH : ∀ n, padicGe p N
      (truncLog N (H n) -
        ∑ k ∈ Finset.Icc 1 N, (-1 : ℚ) ^ (k - 1) / (k : ℚ) * (p : ℚ) ^ (2 * k) * S k * Psum k n) := by
    intro n
    have h1 := truncLog_prod_padicGe (M := N) hp (Finset.range n)
      (fun m => ∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)))
      (fun m _ => padicGe_prod_sub_one hp _ _ (fun t ht => hfactor_ge2 m t ht))
    have h2 : padicGe p N
        (∑ m ∈ Finset.range n,
          (truncLog N (∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
            (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ))) -
          ∑ t ∈ Finset.Icc 1 ((p - 1) / 2),
            truncLog N (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)))) := by
      refine padicGe_sum hp _ _ (fun m _ => ?_)
      exact truncLog_prod_padicGe (M := N) hp _ _ (fun t ht => hfactor_ge2 m t ht)
    have hdouble :
        ∑ m ∈ Finset.range n, ∑ t ∈ Finset.Icc 1 ((p - 1) / 2),
          truncLog N (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)) =
        ∑ k ∈ Finset.Icc 1 N, (-1 : ℚ) ^ (k - 1) / (k : ℚ) * (p : ℚ) ^ (2 * k) * S k * Psum k n := by
      simp only [truncLog, add_sub_cancel_left]
      rw [Finset.sum_comm]
      have hswap : ∀ t ∈ Finset.Icc 1 ((p - 1) / 2),
          ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc 1 N,
            (-1 : ℚ) ^ (k - 1) * ((p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)) ^ k / (k : ℚ) =
          ∑ k ∈ Finset.Icc 1 N,
            ((-1 : ℚ) ^ (k - 1) / (k : ℚ) * (p : ℚ) ^ (2 * k) *
              ((1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) ^ k)) * Psum k n := by
        intro t _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [Psum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [div_pow, mul_pow, ← pow_mul]
        ring
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [S, Finset.mul_sum, Finset.sum_mul]
    have hcomb := padicGe_add h1 h2 hp
    rw [Finset.sum_sub_distrib, hdouble] at hcomb
    convert hcomb using 1; ring
  -- Now show padicGe p N (truncLog N R)
  have hlogR_diff : padicGe p N (truncLog N R - (truncLog N (H (a + b)) - truncLog N (H a) - truncLog N (H b))) := by
    have h1 := truncLog_add_padicGe (M := N) hp hR_ge2 (padicGe_mul_sub_one hp (hH_ge2 a) (hH_ge2 b))
    rw [hR_eq] at h1
    have h2 := truncLog_add_padicGe (M := N) hp (hH_ge2 a) (hH_ge2 b)
    have hsub := padicGe_sub (padicGe_neg h1) h2 hp
    convert hsub using 1; ring
  have hlog_sum_ge : padicGe p N
      (∑ k ∈ Finset.Icc 1 N, (-1 : ℚ) ^ (k - 1) / (k : ℚ) * (p : ℚ) ^ (2 * k) * S k *
        (Psum k (a + b) - Psum k a - Psum k b)) := by
    refine padicGe_sum hp _ _ (fun k hk => ?_)
    simp only [Finset.mem_Icc] at hk
    rcases odd_faulhaber_dvd k hk.1 with ⟨Rk, hRk_eval, hRk_dvd⟩
    have hPdiff : ((2 * k + 1).factorial : ℚ) * (Psum k (a + b) - Psum k a - Psum k b) =
        ((Rk.eval ((a : ℤ) + (b : ℤ)) - Rk.eval (a : ℤ) - Rk.eval (b : ℤ) : ℤ) : ℚ) := by
      have h1 := hRk_eval (a + b)
      have h2 := hRk_eval a
      have h3 := hRk_eval b
      rw [Nat.cast_add] at h1
      rw [Int.cast_sub, Int.cast_sub, h1, h2, h3]
      simp only [Psum]; ring
    have hpow_ab : (p : ℤ) ^ (padicValNat p a + padicValNat p b + padicValNat p (a + b)) ∣
        ((a : ℤ) * (b : ℤ) * ((a : ℤ) + (b : ℤ))) := by
      have h1 : (p : ℤ) ^ padicValNat p a ∣ (a : ℤ) := Int.ofNat_dvd.mpr pow_padicValNat_dvd
      have h2 : (p : ℤ) ^ padicValNat p b ∣ (b : ℤ) := Int.ofNat_dvd.mpr pow_padicValNat_dvd
      have h3 : (p : ℤ) ^ padicValNat p (a + b) ∣ ((a + b : ℕ) : ℤ) := Int.ofNat_dvd.mpr pow_padicValNat_dvd
      push_cast at h3
      rw [pow_add, pow_add]
      exact mul_dvd_mul (mul_dvd_mul h1 h2) h3
    have hRk_padic : padicGe p (padicValNat p a + padicValNat p b + padicValNat p (a + b))
        (((2 * k + 1).factorial : ℚ) * (Psum k (a + b) - Psum k a - Psum k b)) := by
      rw [hPdiff]
      exact padicGe_int (dvd_trans hpow_ab (hRk_dvd a b))
    have hF_pos : 0 < (2 * k + 1).factorial := Nat.factorial_pos _
    have hF_ne : ((2 * k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hF_pos)
    by_cases hk1 : k = 1
    · subst hk1
      have hW : padicGe p 3 ((p : ℚ) ^ 2 * S 1) := by
        simpa [S] using wolstenholme_half_sum p hp hp5
      have h6_cop : Nat.Coprime (2 * 1 + 1).factorial p := by
        norm_num
        exact (hp.coprime_iff_not_dvd.mpr (fun hd => by
          rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hd) with h2 | h3
          · have := Nat.le_of_dvd (by omega) h2; omega
          · have := Nat.le_of_dvd (by omega) h3; omega)).symm
      have hP1 : padicGe p (padicValNat p a + padicValNat p b + padicValNat p (a + b))
          (Psum 1 (a + b) - Psum 1 a - Psum 1 b) :=
        padicGe_of_mul_coprime hp h6_cop hRk_padic
      have hm := padicGe_mul hW hP1
      have hN_eq : 3 + (padicValNat p a + padicValNat p b + padicValNat p (a + b)) = N := by
        simp only [N]; omega
      rw [hN_eq] at hm
      convert hm using 1
      simp
    · have hk2 : 2 ≤ k := by omega
      have hSk : padicGe p 0 (S k) := by
        refine padicGe_sum hp _ _ (fun t ht => ?_)
        simp only [Finset.mem_Icc] at ht
        have hcop : Nat.Coprime ((t * (p - t)) ^ k) p := by
          apply Nat.Coprime.pow_left
          have h1 : Nat.Coprime t p :=
            (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
          have h2 : Nat.Coprime (p - t) p :=
            (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
          exact h1.mul_left h2
        exact ⟨1, (t * (p - t)) ^ k, hcop, by push_cast; simp⟩
      have hp2k : padicGe p (2 * k) ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k)) := by
        exact ⟨(-1 : ℤ) ^ (k - 1), 1, Nat.coprime_one_left p, by push_cast; ring⟩
      have hnum : padicGe p (2 * k + (padicValNat p a + padicValNat p b + padicValNat p (a + b)))
          (((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k)) * S k *
            (((2 * k + 1).factorial : ℚ) * (Psum k (a + b) - Psum k a - Psum k b))) := by
        have h1 := padicGe_mul hp2k hSk
        rw [add_zero] at h1
        exact padicGe_mul h1 hRk_padic
      -- Bound: 3 + padicValNat p k + padicValNat p (2*k+1)! <= 2*k
      have hval_bound : 3 + padicValNat p k + padicValNat p (2 * k + 1).factorial ≤ 2 * k := by
        have hfb := padicValNat_factorial_bound (m := 2 * k + 1) hp hp5
        have h4v : 4 * padicValNat p k ≤ k := by
          have hpow : 5 ^ padicValNat p k ≤ k := by
            calc 5 ^ padicValNat p k ≤ p ^ padicValNat p k := Nat.pow_le_pow_left hp5 _
              _ ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
          have hlin : ∀ v : ℕ, 4 * v ≤ 5 ^ v := by
            intro v
            induction v with
            | zero => simp
            | succ v ih => have h1 : 1 ≤ 5 ^ v := Nat.one_le_pow _ _ (by omega); rw [pow_succ]; omega
          exact le_trans (hlin _) hpow
        by_cases hk2' : k = 2
        · subst hk2'
          have hv2 : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega)
          omega
        · have hk3 : 3 ≤ k := by omega
          omega
      have hdiv1 := padicGe_div_nat hp (by omega : 0 < k) hnum
        (e2 := N + padicValNat p (2 * k + 1).factorial) (by simp only [N]; omega)
      have hdiv2 := padicGe_div_nat hp hF_pos hdiv1 (e2 := N) (le_refl _)
      convert hdiv2 using 1
      field_simp [hF_ne]
  have hlog_Hdiff : padicGe p N (truncLog N (H (a + b)) - truncLog N (H a) - truncLog N (H b)) := by
    have h1 := padicGe_sub (padicGe_sub (hlogH (a + b)) (hlogH a) hp) (hlogH b) hp
    have hcomb := padicGe_add h1 hlog_sum_ge hp
    have hsum_eq :
        (∑ k ∈ Finset.Icc 1 N, (-1 : ℚ) ^ (k - 1) / ↑k * ↑p ^ (2 * k) * S k * Psum k (a + b)) -
        (∑ k ∈ Finset.Icc 1 N, (-1 : ℚ) ^ (k - 1) / ↑k * ↑p ^ (2 * k) * S k * Psum k a) -
        (∑ k ∈ Finset.Icc 1 N, (-1 : ℚ) ^ (k - 1) / ↑k * ↑p ^ (2 * k) * S k * Psum k b) =
        ∑ k ∈ Finset.Icc 1 N,
          (-1 : ℚ) ^ (k - 1) / ↑k * ↑p ^ (2 * k) * S k * (Psum k (a + b) - Psum k a - Psum k b) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    convert hcomb using 1
    linarith
  have hlogR : padicGe p N (truncLog N R) := by
    have h := padicGe_add hlogR_diff hlog_Hdiff hp
    convert h using 1; ring
  have hR_geN : padicGe p N (R - 1) := padicGe_of_truncLog hp hR_ge2 hlogR le_rfl
  have hdiff_geN : padicGe p N ((((Nat.choose ((a + b) * p) (b * p) : ℤ) - (Nat.choose (a + b) b : ℤ)) : ℤ) : ℚ) := by
    have hm := padicGe_mul hR_geN (padicGe_int_zero p (Nat.choose (a + b) b : ℤ))
    rw [add_zero] at hm
    convert hm using 1
    simp only [R]; push_cast; field_simp [hC_ne]
  exact (padicGe_int_iff hp).mp hdiff_geN

private lemma s_div_term_dvd (p n r j : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hj : 1 ≤ j) :
    (p : ℤ) ^ (3 * r) ∣
      (Ring.choose (-(n * p ^ r : ℤ)) (j * p) * Ring.choose (-(3 * (n * p ^ r : ℤ))) (j * p) -
       Ring.choose (-(n * p ^ (r - 1) : ℤ)) j * Ring.choose (-(3 * (n * p ^ (r - 1) : ℤ))) j) := by
  have : Fact p.Prime := ⟨hp⟩
  set a := n * p ^ (r - 1)
  have ha : 1 ≤ a := Nat.mul_pos hn (pow_pos hp.pos (r - 1))
  have hap : a * p = n * p ^ r := by
    simp only [a]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
  have hva : r - 1 ≤ padicValNat p a := by
    have : p ^ (r - 1) ∣ a := dvd_mul_left (p ^ (r - 1)) n
    exact (padicValNat_dvd_iff_le (by omega)).mp this
  have hcast_ap : (n : ℤ) * (p : ℤ) ^ r = ((a * p : ℕ) : ℤ) := by
    rw [hap]; push_cast; rfl
  have hcast_a : (n : ℤ) * (p : ℤ) ^ (r - 1) = (a : ℤ) := by
    simp only [a]; push_cast; rfl
  rw [hcast_ap, hcast_a,
      term_eq_nat_choose (a * p) (j * p) (Nat.mul_pos ha hp.pos),
      term_eq_nat_choose a j ha]
  push_cast
  -- Helper: for any A >= 1, (A + j) * C(A + j - 1, j) = A * C(A + j, j)
  have hchoose_shift : ∀ (A K : ℕ), 1 ≤ A →
      (A + K) * Nat.choose (A + K - 1) K = A * Nat.choose (A + K) K := by
    intro A K hA
    have h := Nat.add_one_mul_choose_eq (A + K - 1) K
    -- (A + K - 1 + 1) * C(A + K - 1, K) = C(A + K, K + 1) * (K + 1) -- wait, use choose_mul_succ_eq or direct!
    have h1 := Nat.choose_symm_of_eq_add (show A + K = K + A by omega)
    have h2 : A * Nat.choose (A + K) A = (A + K) * Nat.choose (A + K - 1) (A - 1) := by
      have := Nat.add_one_mul_choose_eq (A + K - 1) (A - 1)
      have e1 : A + K - 1 + 1 = A + K := by omega
      have e2 : A - 1 + 1 = A := by omega
      rw [e1, e2] at this
      linarith
    have h3 : Nat.choose (A + K - 1) (A - 1) = Nat.choose (A + K - 1) K :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [h1, ← h3, ← h2]
  -- Helper: for any A >= 1, padicGe p (3 + 2 * v_p(A) + v_p(j)) (C(A*p + j*p - 1, j*p) - C(A + j - 1, j))
  have hdiff_ge : ∀ (A : ℕ), 1 ≤ A →
      padicGe p (3 + 2 * padicValNat p A + padicValNat p j)
        (((Nat.choose (A * p + j * p - 1) (j * p) : ℤ) - (Nat.choose (A + j - 1) j : ℤ) : ℤ) : ℚ) := by
    intro A hA
    have hkaz := kazandzidis_dvd p A j hp hp5 hA hj
    have h1 := hchoose_shift (A * p) (j * p) (Nat.mul_pos hA hp.pos)
    have h2 := hchoose_shift A j hA
    have h1' : (A + j) * Nat.choose (A * p + j * p - 1) (j * p) = A * Nat.choose ((A + j) * p) (j * p) := by
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      have e1 : (A + j) * p = A * p + j * p := by ring
      calc (A + j) * Nat.choose (A * p + j * p - 1) (j * p) * p
          = (A * p + j * p) * Nat.choose (A * p + j * p - 1) (j * p) := by ring
        _ = A * p * Nat.choose (A * p + j * p) (j * p) := h1
        _ = A * Nat.choose ((A + j) * p) (j * p) * p := by rw [e1]; ring
    have hsub_id : ((A + j : ℕ) : ℚ) *
        (((Nat.choose (A * p + j * p - 1) (j * p) : ℤ) - (Nat.choose (A + j - 1) j : ℤ) : ℤ) : ℚ) =
        (A : ℚ) * (((Nat.choose ((A + j) * p) (j * p) : ℤ) - (Nat.choose (A + j) j : ℤ) : ℤ) : ℚ) := by
      have h1q : ((A + j : ℕ) : ℚ) * (Nat.choose (A * p + j * p - 1) (j * p) : ℚ) =
          (A : ℚ) * (Nat.choose ((A + j) * p) (j * p) : ℚ) := by exact_mod_cast h1'
      have h2q : ((A + j : ℕ) : ℚ) * (Nat.choose (A + j - 1) j : ℚ) =
          (A : ℚ) * (Nat.choose (A + j) j : ℚ) := by exact_mod_cast h2
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      linarith
    have hA_padic : padicGe p (padicValNat p A) (A : ℚ) :=
      padicGe_int (Int.ofNat_dvd.mpr pow_padicValNat_dvd)
    have hkaz_padic : padicGe p (3 + padicValNat p A + padicValNat p j + padicValNat p (A + j))
        (((Nat.choose ((A + j) * p) (j * p) : ℤ) - (Nat.choose (A + j) j : ℤ) : ℤ) : ℚ) :=
      padicGe_int hkaz
    have hprod := padicGe_mul hA_padic hkaz_padic
    rw [← hsub_id] at hprod
    have hdiv := padicGe_div_nat hp (by omega : 0 < A + j) hprod
      (e2 := 3 + 2 * padicValNat p A + padicValNat p j) (by omega)
    have hAj_ne : ((A + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    convert hdiv using 1
    field_simp [hAj_ne]
  -- Helper: for any A >= 1, padicGe p (padicValNat p A - padicValNat p j) (C(A + j - 1, j))
  have hval_ge : ∀ (A : ℕ), 1 ≤ A →
      padicGe p (padicValNat p A - padicValNat p j) ((Nat.choose (A + j - 1) j : ℤ) : ℚ) := by
    intro A hA
    by_cases hle : padicValNat p A ≤ padicValNat p j
    · have : padicValNat p A - padicValNat p j = 0 := Nat.sub_eq_zero_of_le hle
      rw [this]; exact padicGe_int_zero p _
    · push Not at hle
      have hv_sum : padicValNat p (A + j) = padicValNat p j := by
        have hvj_dvd : p ^ padicValNat p j ∣ A + j :=
          dvd_add (dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd) pow_padicValNat_dvd
        have hvj1_ndvd : ¬ p ^ (padicValNat p j + 1) ∣ A + j := by
          intro hd
          have hA_dvd : p ^ (padicValNat p j + 1) ∣ A :=
            dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd
          have hj_dvd : p ^ (padicValNat p j + 1) ∣ j := (Nat.dvd_add_right hA_dvd).mp hd
          have := (padicValNat_dvd_iff_le (by omega : j ≠ 0)).mp hj_dvd
          omega
        have h1 : padicValNat p j ≤ padicValNat p (A + j) :=
          (padicValNat_dvd_iff_le (by omega)).mp hvj_dvd
        have h2 : ¬ padicValNat p j + 1 ≤ padicValNat p (A + j) := by
          intro hge
          exact hvj1_ndvd ((padicValNat_dvd_iff_le (by omega)).mpr hge)
        omega
      have h2 := hchoose_shift A j hA
      have h2q : ((A + j : ℕ) : ℚ) * ((Nat.choose (A + j - 1) j : ℤ) : ℚ) =
          (A : ℚ) * ((Nat.choose (A + j) j : ℤ) : ℚ) := by exact_mod_cast h2
      have hA_padic : padicGe p (padicValNat p A) (A : ℚ) :=
        padicGe_int (Int.ofNat_dvd.mpr pow_padicValNat_dvd)
      have hprod := padicGe_mul hA_padic (padicGe_int_zero p (Nat.choose (A + j) j : ℤ))
      rw [add_zero, ← h2q] at hprod
      have hdiv := padicGe_div_nat hp (by omega : 0 < A + j) hprod
        (e2 := padicValNat p A - padicValNat p j) (by rw [hv_sum]; omega)
      have hAj_ne : ((A + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      convert hdiv using 1
      field_simp [hAj_ne]
  have hv3a : padicValNat p (3 * a) = padicValNat p a := by
    rw [padicValNat.mul (by omega) (by omega)]
    have : padicValNat p 3 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    omega
  have hd1 := hdiff_ge a ha
  have hd3 := hdiff_ge (3 * a) (by omega)
  rw [hv3a] at hd3
  have hc1 := hval_ge a ha
  have hc3 := hval_ge (3 * a) (by omega)
  rw [hv3a] at hc3
  have h1p : padicGe p (padicValNat p a - padicValNat p j)
      ((Nat.choose (a * p + j * p - 1) (j * p) : ℤ) : ℚ) := by
    have heq : ((Nat.choose (a * p + j * p - 1) (j * p) : ℤ) : ℚ) =
        (((Nat.choose (a * p + j * p - 1) (j * p) : ℤ) - (Nat.choose (a + j - 1) j : ℤ) : ℤ) : ℚ) +
        ((Nat.choose (a + j - 1) j : ℤ) : ℚ) := by push_cast; ring
    rw [heq]
    exact padicGe_add (padicGe_mono hd1 (by omega)) hc1 hp
  have hterm1 := padicGe_mul hd1 hc3
  have hterm2 := padicGe_mul h1p hd3
  have h3r_le1 : 3 * r ≤ 3 + 2 * padicValNat p a + padicValNat p j + (padicValNat p a - padicValNat p j) := by omega
  have h3r_le2 : 3 * r ≤ (padicValNat p a - padicValNat p j) + (3 + 2 * padicValNat p a + padicValNat p j) := by omega
  have htot := padicGe_add (padicGe_mono hterm1 h3r_le1) (padicGe_mono hterm2 h3r_le2) hp
  have hfinal : padicGe p (3 * r)
      ((((Nat.choose (a * p + j * p - 1) (j * p) : ℤ) * (Nat.choose (3 * (a * p) + j * p - 1) (j * p) : ℤ) -
         (Nat.choose (a + j - 1) j : ℤ) * (Nat.choose (3 * a + j - 1) j : ℤ)) : ℤ) : ℚ) := by
    convert htot using 1
    have e3 : 3 * (a * p) = 3 * a * p := by ring
    rw [e3]; push_cast; ring
  exact (padicGe_int_iff hp).mp hfinal

private lemma s_div_dvd (p n r : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (p : ℤ) ^ (3 * r) ∣
      ((∑ k ∈ (Finset.range (n * p ^ r + 1)).filter (fun k => p ∣ k),
          Ring.choose (-(n * p ^ r : ℤ)) k * Ring.choose (-(3 * (n * p ^ r : ℤ))) k) -
       (∑ j ∈ Finset.range (n * p ^ (r - 1) + 1),
          Ring.choose (-(n * p ^ (r - 1) : ℤ)) j * Ring.choose (-(3 * (n * p ^ (r - 1) : ℤ))) j)) := by
  have hreindex :
      ∑ k ∈ (Finset.range (n * p ^ r + 1)).filter (fun k => p ∣ k),
        Ring.choose (-(n * p ^ r : ℤ)) k * Ring.choose (-(3 * (n * p ^ r : ℤ))) k =
      ∑ j ∈ Finset.range (n * p ^ (r - 1) + 1),
        Ring.choose (-(n * p ^ r : ℤ)) (j * p) * Ring.choose (-(3 * (n * p ^ r : ℤ))) (j * p) := by
    symm
    refine Finset.sum_bij (fun j _ => j * p) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
      refine ⟨?_, dvd_mul_left p j⟩
      have hmp : n * p ^ r = n * p ^ (r - 1) * p := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
      rw [hmp]
      have : j * p ≤ n * p ^ (r - 1) * p := Nat.mul_le_mul_right p (by omega)
      omega
    · intro j1 _ j2 _ h; exact Nat.eq_of_mul_eq_mul_right hp.pos h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rcases hk.2 with ⟨j, rfl⟩
      refine ⟨j, ?_, mul_comm j p⟩
      simp only [Finset.mem_range]
      have hmp : n * p ^ r = n * p ^ (r - 1) * p := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
      rw [hmp] at hk
      by_contra hge; push Not at hge
      have : (n * p ^ (r - 1) + 1) * p ≤ j * p := Nat.mul_le_mul_right p hge
      nlinarith [hp.pos]
    · intro j _; rfl
  rw [hreindex, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun j _ => ?_)
  cases j with
  | zero => rw [zero_mul, Ring.choose_zero_right, Ring.choose_zero_right, Ring.choose_zero_right, Ring.choose_zero_right]; norm_num
  | succ j => exact s_div_term_dvd p n r (j + 1) hp hp5 hn hr (by omega)

theorem wishpool_solution : wishpool_target_prop := by
  intro p n r hp hp5 hn hr
  have hn1 : 1 ≤ n := by omega
  set m := n * p ^ r
  have hsplit :
      ∑ k ∈ Finset.range (m + 1),
        Ring.choose (-(m : ℤ)) k * Ring.choose (-(3 * (m : ℤ))) k =
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => p ∣ k),
        Ring.choose (-(m : ℤ)) k * Ring.choose (-(3 * (m : ℤ))) k) +
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ p ∣ k),
        Ring.choose (-(m : ℤ)) k * Ring.choose (-(3 * (m : ℤ))) k) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hcast_m : (m : ℤ) = (n : ℤ) * (p : ℤ) ^ r := by simp [m]
  have hcast_m' : ((n * p ^ (r - 1) : ℕ) : ℤ) = (n : ℤ) * (p : ℤ) ^ (r - 1) := by push_cast; rfl
  dsimp only
  rw [hsplit]
  simp_rw [hcast_m, hcast_m']
  have h1 := s_div_dvd p n r hp hp5 hn1 hr
  have h2 := s_not_dvd p n r hp hp5 hn1 hr
  have hadd := dvd_add h1 h2
  convert hadd using 1
  ring
