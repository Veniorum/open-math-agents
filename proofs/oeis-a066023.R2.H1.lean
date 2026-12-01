import OMAReductions.R_oeis_a066023_R2
import Mathlib

/-- Scan of `m = r + (n + 1) * j` for `j < J`. -/
def oma_aux_a066023_inner (n r : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    (decide (r + (n + 1) * j ≤ n) || decide (n ^ 3 ≤ r + (n + 1) * j) ||
      decide (((r + (n + 1) * j) ^ 7 + 1) % (n ^ 7 + 1) ≠ 0)) && oma_aux_a066023_inner n r j

lemma oma_aux_a066023_inner_sound (n r : ℕ) : ∀ J : ℕ, oma_aux_a066023_inner n r J = true →
    ∀ j : ℕ, j < J → n < r + (n + 1) * j → r + (n + 1) * j < n ^ 3 →
    ((r + (n + 1) * j) ^ 7 + 1) % (n ^ 7 + 1) ≠ 0 := by
  intro J
  induction J with
  | zero => intro _ j hj; omega
  | succ J ih =>
    intro h j hj h1 h2
    simp only [oma_aux_a066023_inner, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h3, h4⟩ := h
    rcases Nat.lt_or_ge j J with hlt | hge
    · exact ih h4 j hlt h1 h2
    · have heq : j = J := by omega
      subst heq
      rcases h3 with (h3 | h3) | h3
      · exact absurd h1 (Nat.not_lt.mpr h3)
      · exact absurd h2 (Nat.not_lt.mpr h3)
      · exact h3

/-- Scan of the residues `r < R` modulo `n + 1` that are roots of `x ^ 7 + 1`. -/
def oma_aux_a066023_outer (n : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 =>
    (decide ((r ^ 7 + 1) % (n + 1) ≠ 0) || oma_aux_a066023_inner n r (n ^ 2)) &&
      oma_aux_a066023_outer n r

lemma oma_aux_a066023_outer_sound (n : ℕ) : ∀ R : ℕ, oma_aux_a066023_outer n R = true →
    ∀ r : ℕ, r < R → (r ^ 7 + 1) % (n + 1) = 0 → oma_aux_a066023_inner n r (n ^ 2) = true := by
  intro R
  induction R with
  | zero => intro _ r hr; omega
  | succ R ih =>
    intro h r hr h0
    simp only [oma_aux_a066023_outer, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h3, h4⟩ := h
    rcases Nat.lt_or_ge r R with hlt | hge
    · exact ih h4 r hlt h0
    · have heq : r = R := by omega
      subst heq
      rcases h3 with h3 | h3
      · exact absurd h0 h3
      · exact h3

def oma_aux_a066023_all : ℕ → Bool
  | 0 => true
  | n + 1 => oma_aux_a066023_outer n (n + 1) && oma_aux_a066023_all n

lemma oma_aux_a066023_all_sound : ∀ B : ℕ, oma_aux_a066023_all B = true →
    ∀ n : ℕ, n < B → oma_aux_a066023_outer n (n + 1) = true := by
  intro B
  induction B with
  | zero => intro _ n hn; omega
  | succ B ih =>
    intro h n hn
    simp only [oma_aux_a066023_all, Bool.and_eq_true] at h
    obtain ⟨h3, h4⟩ := h
    rcases Nat.lt_or_ge n B with hlt | hge
    · exact ih h4 n hlt
    · have heq : n = B := by omega
      subst heq
      exact h3

lemma oma_aux_a066023_check : oma_aux_a066023_all 51 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a066023_R2.H1 := by
  intro n hn1 hn50 m hm1 hm2 hdvd
  have hout := oma_aux_a066023_all_sound 51 oma_aux_a066023_check n (by omega)
  have hmod : (m ^ 7 + 1) % (n ^ 7 + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hd : n + 1 ∣ n ^ 7 + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow n 1 (by decide : Odd 7)
    simpa only [one_pow] using h
  have hd2 : n + 1 ∣ m ^ 7 + 1 := hd.trans hdvd
  have hcong : ((m % (n + 1)) ^ 7 + 1) % (n + 1) = (m ^ 7 + 1) % (n + 1) :=
    ((Nat.mod_modEq m (n + 1)).pow 7).add_right 1
  have hr : ((m % (n + 1)) ^ 7 + 1) % (n + 1) = 0 := by
    rw [hcong]; exact Nat.mod_eq_zero_of_dvd hd2
  have hin := oma_aux_a066023_outer_sound n (n + 1) hout (m % (n + 1))
    (Nat.mod_lt _ (Nat.succ_pos n)) hr
  have hj : m / (n + 1) < n ^ 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos n)]
    calc m < n ^ 3 := hm2
      _ = n ^ 2 * n := by ring
      _ ≤ n ^ 2 * (n + 1) := Nat.mul_le_mul_left _ (Nat.le_succ n)
  have hm : m % (n + 1) + (n + 1) * (m / (n + 1)) = m := Nat.mod_add_div m (n + 1)
  have hfin := oma_aux_a066023_inner_sound n (m % (n + 1)) (n ^ 2) hin (m / (n + 1)) hj
    (by rw [hm]; exact hm1) (by rw [hm]; exact hm2)
  rw [hm] at hfin
  exact hfin hmod
