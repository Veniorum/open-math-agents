import OMAReductions.R_oeis_a307368_R1
import Mathlib

/-- no divisor d of n with 2 <= d <= k -/
def oma_aux_nd (n : ℕ) : ℕ → Bool
  | 0 => true
  | (k + 1) => (decide (k = 0) || decide (n ≤ k + 1) || decide (n % (k + 1) ≠ 0)) && oma_aux_nd n k

theorem oma_aux_nd_sound (n : ℕ) :
    ∀ k, oma_aux_nd n k = true → ∀ d, 2 ≤ d → d ≤ k → d < n → ¬ d ∣ n := by
  intro k
  induction k with
  | zero => intro _ d h2 hk _; omega
  | succ k ih =>
    intro h d h2 hk hn
    simp only [oma_aux_nd, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h3⟩ := h
    rcases Nat.lt_or_ge d (k + 1) with hlt | hge
    · exact ih h3 d h2 (by omega) hn
    · have hd : d = k + 1 := by omega
      subst hd
      rcases h1 with (h1 | h1) | h1
      · omega
      · omega
      · intro hdvd
        exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

def oma_aux_isPrime (n b : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < (b + 1) * (b + 1)) && oma_aux_nd n b

theorem oma_aux_isPrime_sound (n b : ℕ) (h : oma_aux_isPrime n b = true) : n.Prime := by
  simp only [oma_aux_isPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hb⟩, hnd⟩ := h
  rw [Nat.prime_def_le_sqrt]
  have hs : Nat.sqrt n < b + 1 := Nat.sqrt_lt.mpr hb
  have hs2 : Nat.sqrt n < n := Nat.sqrt_lt_self (by omega)
  exact ⟨h2, fun m hm2 hms => oma_aux_nd_sound n b hnd m hm2 (by omega) (by omega)⟩

def oma_aux_chk : ℕ → List ℕ → Bool
  | _, [] => true
  | a, p :: ps =>
    oma_aux_isPrime p 8 && oma_aux_isPrime (2 * a * p - 1) 169 && oma_aux_chk (a + 1) ps

theorem oma_aux_chk_sound (l : List ℕ) :
    ∀ a, oma_aux_chk a l = true → ∀ i, i < l.length →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * (a + i) * p = q + 1 := by
  induction l with
  | nil => intro a _ i hi; simp at hi
  | cons p ps ih =>
    intro a h i hi
    simp only [oma_aux_chk, Bool.and_eq_true] at h
    obtain ⟨⟨hp, hq⟩, hrest⟩ := h
    cases i with
    | zero =>
      have hpp := oma_aux_isPrime_sound _ _ hp
      have hqq := oma_aux_isPrime_sound _ _ hq
      have h2 : 2 ≤ 2 * a * p - 1 := hqq.two_le
      refine ⟨p, 2 * a * p - 1, hpp, hqq, ?_⟩
      show 2 * a * p = 2 * a * p - 1 + 1
      omega
    | succ j =>
      have hj : j < ps.length := by
        simp only [List.length_cons] at hi
        omega
      obtain ⟨p', q', h1, h2, h3⟩ := ih (a + 1) hrest j hj
      have e : a + (j + 1) = a + 1 + j := by omega
      rw [e]
      exact ⟨p', q', h1, h2, h3⟩

def oma_aux_W : List ℕ :=
  [2, 2, 2, 3, 2, 2, 3, 2, 3, 3, 2, 2, 7, 3, 2, 7, 2, 2, 3, 2, 2, 3, 3, 5, 3, 2, 2, 3, 3, 3, 7, 2, 2, 13, 2, 5, 31, 2, 3, 3, 2, 2, 3, 3, 2, 7, 3, 2, 3, 2, 5, 3, 2, 11, 7, 2, 2, 3, 3, 2, 7, 5, 2, 3, 3, 2, 3, 2, 19, 3, 2, 3, 7, 3, 3, 7, 2, 2, 13, 3, 5, 3, 2, 3, 3, 5, 2, 7, 23, 2, 19, 2, 3, 3, 2, 2, 13, 3, 3, 3, 5, 5, 3, 5, 2, 7, 3, 2, 3, 2, 2, 7, 3, 3, 7, 2, 2, 13, 11, 2, 7, 2, 2, 3, 2, 2, 3, 5, 3, 31, 2, 5, 3, 23, 3, 19, 2, 3, 13, 3, 2, 7, 2, 3, 7, 5, 2, 3, 5, 2, 7, 2, 7, 13, 2, 5, 3, 2, 3, 7, 2, 2, 3, 3, 2, 79, 5, 7, 3, 3, 2, 3, 2, 13, 3, 5, 3, 19, 5, 2, 79, 2, 3, 3, 2, 2, 7, 2, 5, 7, 11, 3, 19, 3, 5, 37, 2, 3, 3, 5, 11, 37, 2, 3, 3, 2, 2, 13, 5, 2, 7, 11, 3, 3, 2, 2, 3, 3, 11, 3, 2, 2, 7, 5, 13, 7, 2, 2, 3, 2, 5, 37, 29, 5, 3, 29, 2, 3, 3, 3, 7, 2, 2, 13, 17, 2, 3, 2, 3, 3, 11, 3, 7, 3, 2, 7, 11, 2, 3, 2, 5, 3, 2, 3, 7, 2, 3, 3, 3, 3, 7, 2, 2, 31, 5, 2, 7, 3, 5, 7, 2, 5, 3, 11, 3, 7, 3, 2, 3, 11, 2, 13, 2, 5, 7, 29, 2, 3, 11, 5]

theorem oma_aux_W_ok : oma_aux_chk 1 oma_aux_W = true := by decide +kernel

theorem oma_aux_W_len : oma_aux_W.length = 300 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a307368_R1.H1 := by
  intro a ha h0
  obtain ⟨p, q, hp, hq, h⟩ :=
    oma_aux_chk_sound oma_aux_W 1 oma_aux_W_ok (a - 1) (by rw [oma_aux_W_len]; omega)
  have e : 1 + (a - 1) = a := by omega
  rw [e] at h
  exact ⟨p, q, hp, hq, h⟩
