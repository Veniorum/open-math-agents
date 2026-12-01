import OMAReductions.R_oeis_a368196_R1
import Mathlib

open OMA.S_oeis_a368196

/-- Trial division by all d below 67; a correct primality test for n below 4489. -/
def oma_aux_isP (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 67).all (fun d => decide (d < 2 ∨ n < d * d ∨ n % d ≠ 0))

theorem oma_aux_isP_iff (n : ℕ) (hn : n < 4489) : oma_aux_isP n = true ↔ n.Prime := by
  unfold oma_aux_isP
  rw [Nat.prime_def_le_sqrt]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    have hm67 : m < 67 := by
      by_contra hc
      have h67 : 67 * 67 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hmod : n % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rcases h m hm67 with h1 | h1 | h1
    · omega
    · omega
    · exact h1 hmod
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · by_cases hdd : n < d * d
      · exact Or.inr (Or.inl hdd)
      · refine Or.inr (Or.inr (fun hmod => ?_))
        exact h d (by omega) (Nat.le_sqrt.mpr (by omega)) (Nat.dvd_of_mod_eq_zero hmod)

/-- The primes below 4489. -/
def oma_aux_PL : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
   547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
   811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
   947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
   1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
   1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
   1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
   1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
   1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
   1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
   1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
   2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287,
   2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
   2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
   2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
   2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
   2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079,
   3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257,
   3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
   3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571,
   3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727,
   3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907,
   3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
   4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231,
   4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409,
   4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483]

theorem oma_aux_PL_eq : (List.range 4489).filter oma_aux_isP = oma_aux_PL := by
  decide +kernel

theorem oma_aux_mem_PL (m : ℕ) : m ∈ oma_aux_PL ↔ m < 4489 ∧ m.Prime := by
  rw [← oma_aux_PL_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (oma_aux_isP_iff m h1).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (oma_aux_isP_iff m h1).mpr h2⟩

theorem oma_aux_PL_nodup : oma_aux_PL.Nodup := by
  rw [← oma_aux_PL_eq]
  exact List.Nodup.filter _ List.nodup_range

def oma_aux_pi (x : ℕ) : ℕ := (oma_aux_PL.filter (fun p => decide (p ≤ x))).length

theorem oma_aux_pi_eq (x : ℕ) (hx : x < 4489) : Nat.primeCounting x = oma_aux_pi x := by
  unfold oma_aux_pi
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ oma_aux_PL_nodup)]
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext m
  rw [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter, oma_aux_mem_PL,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by omega, h2⟩, by omega⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by omega, h2⟩

def oma_aux_pp (x : ℕ) : ℕ := Nat.findGreatest (fun p => oma_aux_isP p = true) (x - 1)

theorem oma_aux_pp_eq (x : ℕ) (h3 : 3 ≤ x) (hx : x < 4489) : prevPrime x = oma_aux_pp x := by
  have h2 : oma_aux_isP 2 = true := by decide +kernel
  have hspec : oma_aux_isP (Nat.findGreatest (fun p => oma_aux_isP p = true) (x - 1)) = true :=
    Nat.findGreatest_spec (P := fun p => oma_aux_isP p = true) (m := 2) (by omega) h2
  have hle : Nat.findGreatest (fun p => oma_aux_isP p = true) (x - 1) ≤ x - 1 :=
    Nat.findGreatest_le _
  unfold prevPrime oma_aux_pp
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨(oma_aux_isP_iff _ (by omega)).mp hspec, by omega⟩
  · rintro q ⟨hq1, hq2⟩
    exact Nat.le_findGreatest (by omega) ((oma_aux_isP_iff q (by omega)).mpr hq1)

def oma_aux_g (x : ℕ) : ℕ :=
  if x = 2 then 2 else if oma_aux_isP x = true then x - oma_aux_pp x else x + oma_aux_pi x

theorem oma_aux_f_eq (x : ℕ) (hx : x < 4489) : f x = oma_aux_g x := by
  unfold f oma_aux_g
  by_cases h2 : x = 2
  · rw [if_pos h2, if_pos h2]
  · rw [if_neg h2, if_neg h2]
    by_cases hp : oma_aux_isP x = true
    · have hprime : x.Prime := (oma_aux_isP_iff x hx).mp hp
      have h3 : 3 ≤ x := by
        have := hprime.two_le
        omega
      rw [if_pos hprime, if_pos hp, oma_aux_pp_eq x h3 hx]
    · have hnp : ¬ x.Prime := fun h => hp ((oma_aux_isP_iff x hx).mpr h)
      rw [if_neg hnp, if_neg hp, oma_aux_pi_eq x hx]

def oma_aux_reach : ℕ → ℕ → Bool
  | 0, x => decide (x = 2)
  | k + 1, x => decide (x = 2) || (decide (x < 4489) && oma_aux_reach k (oma_aux_g x))

theorem oma_aux_reach_sound : ∀ (k x : ℕ), oma_aux_reach k x = true → ∃ j : ℕ, f^[j] x = 2 := by
  intro k
  induction k with
  | zero =>
    intro x h
    simp only [oma_aux_reach, decide_eq_true_eq] at h
    exact ⟨0, h⟩
  | succ k ih =>
    intro x h
    simp only [oma_aux_reach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨0, h⟩
    · obtain ⟨j, hj⟩ := ih _ h2
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, oma_aux_f_eq x h1]
      exact hj

theorem oma_aux_all : (List.range 97).all (fun i => oma_aux_reach 30 (i + 4)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a368196_R1.H1 := by
  unfold OMA.R_oeis_a368196_R1.H1
  intro n hn h4
  have h : oma_aux_reach 30 (n - 4 + 4) = true :=
    List.all_eq_true.mp oma_aux_all (n - 4) (List.mem_range.mpr (by omega))
  have e : n - 4 + 4 = n := by omega
  rw [e] at h
  exact oma_aux_reach_sound 30 n h
