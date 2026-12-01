import OMAReductions.R_oeis_a214625_R1
import Mathlib

open OMA.S_oeis_a214625

lemma oma_aux_fd (v : ℕ) : fdCount v = ∑ p ∈ v.primeFactorsList.toFinset, (Nat.digits 2 (v.primeFactorsList.count p)).sum := by
  simp only [Nat.primeFactorsList_count_eq]
  rfl

lemma oma_aux_d1 : Nat.digits 2 1 = [1] := by
  first | norm_num | simp | decide | rfl
lemma oma_aux_d2 : Nat.digits 2 2 = [0, 1] := by
  first | norm_num | simp | decide | rfl
lemma oma_aux_d3 : Nat.digits 2 3 = [1, 1] := by
  first | norm_num | simp | decide | rfl
lemma oma_aux_d4 : Nat.digits 2 4 = [0, 0, 1] := by
  first | norm_num | simp | decide | rfl
lemma oma_aux_d5 : Nat.digits 2 5 = [1, 0, 1] := by
  first | norm_num | simp | decide | rfl
lemma oma_aux_d6 : Nat.digits 2 6 = [0, 1, 1] := by
  first | norm_num | simp | decide | rfl

lemma oma_aux_f2 : fdCount 2 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f3 : fdCount 3 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f4 : fdCount 4 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f5 : fdCount 5 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f6 : fdCount 6 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f7 : fdCount 7 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f8 : fdCount 8 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f9 : fdCount 9 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f10 : fdCount 10 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f11 : fdCount 11 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f12 : fdCount 12 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f13 : fdCount 13 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f14 : fdCount 14 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f15 : fdCount 15 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f16 : fdCount 16 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f17 : fdCount 17 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f18 : fdCount 18 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f19 : fdCount 19 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f20 : fdCount 20 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f21 : fdCount 21 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f22 : fdCount 22 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f23 : fdCount 23 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f24 : fdCount 24 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f25 : fdCount 25 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f26 : fdCount 26 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f27 : fdCount 27 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f28 : fdCount 28 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f29 : fdCount 29 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f30 : fdCount 30 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f31 : fdCount 31 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f32 : fdCount 32 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f33 : fdCount 33 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f34 : fdCount 34 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f35 : fdCount 35 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f36 : fdCount 36 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f37 : fdCount 37 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f38 : fdCount 38 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f39 : fdCount 39 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f40 : fdCount 40 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f41 : fdCount 41 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f42 : fdCount 42 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f43 : fdCount 43 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f44 : fdCount 44 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f45 : fdCount 45 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f46 : fdCount 46 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f47 : fdCount 47 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f48 : fdCount 48 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f49 : fdCount 49 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f50 : fdCount 50 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f51 : fdCount 51 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f52 : fdCount 52 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f53 : fdCount 53 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f54 : fdCount 54 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f55 : fdCount 55 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f56 : fdCount 56 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f57 : fdCount 57 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f58 : fdCount 58 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f59 : fdCount 59 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f60 : fdCount 60 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f61 : fdCount 61 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f62 : fdCount 62 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f63 : fdCount 63 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f64 : fdCount 64 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f65 : fdCount 65 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f66 : fdCount 66 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f67 : fdCount 67 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f68 : fdCount 68 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f69 : fdCount 69 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f70 : fdCount 70 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f71 : fdCount 71 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f72 : fdCount 72 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f73 : fdCount 73 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f74 : fdCount 74 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f75 : fdCount 75 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f76 : fdCount 76 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f77 : fdCount 77 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f78 : fdCount 78 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f79 : fdCount 79 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f80 : fdCount 80 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f81 : fdCount 81 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f82 : fdCount 82 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f83 : fdCount 83 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f84 : fdCount 84 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f85 : fdCount 85 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f86 : fdCount 86 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f87 : fdCount 87 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f88 : fdCount 88 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f89 : fdCount 89 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f90 : fdCount 90 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f91 : fdCount 91 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f92 : fdCount 92 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f93 : fdCount 93 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f94 : fdCount 94 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f95 : fdCount 95 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f96 : fdCount 96 = 3 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f97 : fdCount 97 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f98 : fdCount 98 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f99 : fdCount 99 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f100 : fdCount 100 = 2 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)
lemma oma_aux_f101 : fdCount 101 = 1 := by
  rw [oma_aux_fd]
  first | (simp [oma_aux_d1, oma_aux_d2, oma_aux_d3, oma_aux_d4, oma_aux_d5, oma_aux_d6]; done) | (simp only [Nat.primeFactorsList_ofNat]; decide)

def oma_aux_Q (k : ℕ) : Prop := ∀ n : ℕ, k ≤ n → n ≤ 101 → ∃ i : ℕ, fdCount (g^[i] n) = 1

lemma oma_aux_step (k c : ℕ) (hc : fdCount k = c) (hq : oma_aux_Q (k + 1))
    (h : c = 1 ∨ (k + 1 ≤ k + c - 1 ∧ k + c - 1 ≤ 101)) : oma_aux_Q k := by
  intro n hkn hn
  rcases Nat.eq_or_lt_of_le hkn with heq | hlt
  · rw [← heq]
    rcases h with h1 | ⟨h2, h3⟩
    · refine ⟨0, ?_⟩
      show fdCount k = 1
      rw [hc, h1]
    · obtain ⟨i, hi⟩ := hq (k + c - 1) h2 h3
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      have hg : g k = k + c - 1 := by
        show k + fdCount k - 1 = k + c - 1
        rw [hc]
      rw [hg]
      exact hi
  · exact hq n (Nat.succ_le_of_lt hlt) hn

lemma oma_aux_q102 : oma_aux_Q 102 := by
  intro n h1 h2
  omega

lemma oma_aux_q101 : oma_aux_Q 101 := oma_aux_step 101 1 oma_aux_f101 oma_aux_q102 (by decide)
lemma oma_aux_q100 : oma_aux_Q 100 := oma_aux_step 100 2 oma_aux_f100 oma_aux_q101 (by decide)
lemma oma_aux_q99 : oma_aux_Q 99 := oma_aux_step 99 2 oma_aux_f99 oma_aux_q100 (by decide)
lemma oma_aux_q98 : oma_aux_Q 98 := oma_aux_step 98 2 oma_aux_f98 oma_aux_q99 (by decide)
lemma oma_aux_q97 : oma_aux_Q 97 := oma_aux_step 97 1 oma_aux_f97 oma_aux_q98 (by decide)
lemma oma_aux_q96 : oma_aux_Q 96 := oma_aux_step 96 3 oma_aux_f96 oma_aux_q97 (by decide)
lemma oma_aux_q95 : oma_aux_Q 95 := oma_aux_step 95 2 oma_aux_f95 oma_aux_q96 (by decide)
lemma oma_aux_q94 : oma_aux_Q 94 := oma_aux_step 94 2 oma_aux_f94 oma_aux_q95 (by decide)
lemma oma_aux_q93 : oma_aux_Q 93 := oma_aux_step 93 2 oma_aux_f93 oma_aux_q94 (by decide)
lemma oma_aux_q92 : oma_aux_Q 92 := oma_aux_step 92 2 oma_aux_f92 oma_aux_q93 (by decide)
lemma oma_aux_q91 : oma_aux_Q 91 := oma_aux_step 91 2 oma_aux_f91 oma_aux_q92 (by decide)
lemma oma_aux_q90 : oma_aux_Q 90 := oma_aux_step 90 3 oma_aux_f90 oma_aux_q91 (by decide)
lemma oma_aux_q89 : oma_aux_Q 89 := oma_aux_step 89 1 oma_aux_f89 oma_aux_q90 (by decide)
lemma oma_aux_q88 : oma_aux_Q 88 := oma_aux_step 88 3 oma_aux_f88 oma_aux_q89 (by decide)
lemma oma_aux_q87 : oma_aux_Q 87 := oma_aux_step 87 2 oma_aux_f87 oma_aux_q88 (by decide)
lemma oma_aux_q86 : oma_aux_Q 86 := oma_aux_step 86 2 oma_aux_f86 oma_aux_q87 (by decide)
lemma oma_aux_q85 : oma_aux_Q 85 := oma_aux_step 85 2 oma_aux_f85 oma_aux_q86 (by decide)
lemma oma_aux_q84 : oma_aux_Q 84 := oma_aux_step 84 3 oma_aux_f84 oma_aux_q85 (by decide)
lemma oma_aux_q83 : oma_aux_Q 83 := oma_aux_step 83 1 oma_aux_f83 oma_aux_q84 (by decide)
lemma oma_aux_q82 : oma_aux_Q 82 := oma_aux_step 82 2 oma_aux_f82 oma_aux_q83 (by decide)
lemma oma_aux_q81 : oma_aux_Q 81 := oma_aux_step 81 1 oma_aux_f81 oma_aux_q82 (by decide)
lemma oma_aux_q80 : oma_aux_Q 80 := oma_aux_step 80 2 oma_aux_f80 oma_aux_q81 (by decide)
lemma oma_aux_q79 : oma_aux_Q 79 := oma_aux_step 79 1 oma_aux_f79 oma_aux_q80 (by decide)
lemma oma_aux_q78 : oma_aux_Q 78 := oma_aux_step 78 3 oma_aux_f78 oma_aux_q79 (by decide)
lemma oma_aux_q77 : oma_aux_Q 77 := oma_aux_step 77 2 oma_aux_f77 oma_aux_q78 (by decide)
lemma oma_aux_q76 : oma_aux_Q 76 := oma_aux_step 76 2 oma_aux_f76 oma_aux_q77 (by decide)
lemma oma_aux_q75 : oma_aux_Q 75 := oma_aux_step 75 2 oma_aux_f75 oma_aux_q76 (by decide)
lemma oma_aux_q74 : oma_aux_Q 74 := oma_aux_step 74 2 oma_aux_f74 oma_aux_q75 (by decide)
lemma oma_aux_q73 : oma_aux_Q 73 := oma_aux_step 73 1 oma_aux_f73 oma_aux_q74 (by decide)
lemma oma_aux_q72 : oma_aux_Q 72 := oma_aux_step 72 3 oma_aux_f72 oma_aux_q73 (by decide)
lemma oma_aux_q71 : oma_aux_Q 71 := oma_aux_step 71 1 oma_aux_f71 oma_aux_q72 (by decide)
lemma oma_aux_q70 : oma_aux_Q 70 := oma_aux_step 70 3 oma_aux_f70 oma_aux_q71 (by decide)
lemma oma_aux_q69 : oma_aux_Q 69 := oma_aux_step 69 2 oma_aux_f69 oma_aux_q70 (by decide)
lemma oma_aux_q68 : oma_aux_Q 68 := oma_aux_step 68 2 oma_aux_f68 oma_aux_q69 (by decide)
lemma oma_aux_q67 : oma_aux_Q 67 := oma_aux_step 67 1 oma_aux_f67 oma_aux_q68 (by decide)
lemma oma_aux_q66 : oma_aux_Q 66 := oma_aux_step 66 3 oma_aux_f66 oma_aux_q67 (by decide)
lemma oma_aux_q65 : oma_aux_Q 65 := oma_aux_step 65 2 oma_aux_f65 oma_aux_q66 (by decide)
lemma oma_aux_q64 : oma_aux_Q 64 := oma_aux_step 64 2 oma_aux_f64 oma_aux_q65 (by decide)
lemma oma_aux_q63 : oma_aux_Q 63 := oma_aux_step 63 2 oma_aux_f63 oma_aux_q64 (by decide)
lemma oma_aux_q62 : oma_aux_Q 62 := oma_aux_step 62 2 oma_aux_f62 oma_aux_q63 (by decide)
lemma oma_aux_q61 : oma_aux_Q 61 := oma_aux_step 61 1 oma_aux_f61 oma_aux_q62 (by decide)
lemma oma_aux_q60 : oma_aux_Q 60 := oma_aux_step 60 3 oma_aux_f60 oma_aux_q61 (by decide)
lemma oma_aux_q59 : oma_aux_Q 59 := oma_aux_step 59 1 oma_aux_f59 oma_aux_q60 (by decide)
lemma oma_aux_q58 : oma_aux_Q 58 := oma_aux_step 58 2 oma_aux_f58 oma_aux_q59 (by decide)
lemma oma_aux_q57 : oma_aux_Q 57 := oma_aux_step 57 2 oma_aux_f57 oma_aux_q58 (by decide)
lemma oma_aux_q56 : oma_aux_Q 56 := oma_aux_step 56 3 oma_aux_f56 oma_aux_q57 (by decide)
lemma oma_aux_q55 : oma_aux_Q 55 := oma_aux_step 55 2 oma_aux_f55 oma_aux_q56 (by decide)
lemma oma_aux_q54 : oma_aux_Q 54 := oma_aux_step 54 3 oma_aux_f54 oma_aux_q55 (by decide)
lemma oma_aux_q53 : oma_aux_Q 53 := oma_aux_step 53 1 oma_aux_f53 oma_aux_q54 (by decide)
lemma oma_aux_q52 : oma_aux_Q 52 := oma_aux_step 52 2 oma_aux_f52 oma_aux_q53 (by decide)
lemma oma_aux_q51 : oma_aux_Q 51 := oma_aux_step 51 2 oma_aux_f51 oma_aux_q52 (by decide)
lemma oma_aux_q50 : oma_aux_Q 50 := oma_aux_step 50 2 oma_aux_f50 oma_aux_q51 (by decide)
lemma oma_aux_q49 : oma_aux_Q 49 := oma_aux_step 49 1 oma_aux_f49 oma_aux_q50 (by decide)
lemma oma_aux_q48 : oma_aux_Q 48 := oma_aux_step 48 2 oma_aux_f48 oma_aux_q49 (by decide)
lemma oma_aux_q47 : oma_aux_Q 47 := oma_aux_step 47 1 oma_aux_f47 oma_aux_q48 (by decide)
lemma oma_aux_q46 : oma_aux_Q 46 := oma_aux_step 46 2 oma_aux_f46 oma_aux_q47 (by decide)
lemma oma_aux_q45 : oma_aux_Q 45 := oma_aux_step 45 2 oma_aux_f45 oma_aux_q46 (by decide)
lemma oma_aux_q44 : oma_aux_Q 44 := oma_aux_step 44 2 oma_aux_f44 oma_aux_q45 (by decide)
lemma oma_aux_q43 : oma_aux_Q 43 := oma_aux_step 43 1 oma_aux_f43 oma_aux_q44 (by decide)
lemma oma_aux_q42 : oma_aux_Q 42 := oma_aux_step 42 3 oma_aux_f42 oma_aux_q43 (by decide)
lemma oma_aux_q41 : oma_aux_Q 41 := oma_aux_step 41 1 oma_aux_f41 oma_aux_q42 (by decide)
lemma oma_aux_q40 : oma_aux_Q 40 := oma_aux_step 40 3 oma_aux_f40 oma_aux_q41 (by decide)
lemma oma_aux_q39 : oma_aux_Q 39 := oma_aux_step 39 2 oma_aux_f39 oma_aux_q40 (by decide)
lemma oma_aux_q38 : oma_aux_Q 38 := oma_aux_step 38 2 oma_aux_f38 oma_aux_q39 (by decide)
lemma oma_aux_q37 : oma_aux_Q 37 := oma_aux_step 37 1 oma_aux_f37 oma_aux_q38 (by decide)
lemma oma_aux_q36 : oma_aux_Q 36 := oma_aux_step 36 2 oma_aux_f36 oma_aux_q37 (by decide)
lemma oma_aux_q35 : oma_aux_Q 35 := oma_aux_step 35 2 oma_aux_f35 oma_aux_q36 (by decide)
lemma oma_aux_q34 : oma_aux_Q 34 := oma_aux_step 34 2 oma_aux_f34 oma_aux_q35 (by decide)
lemma oma_aux_q33 : oma_aux_Q 33 := oma_aux_step 33 2 oma_aux_f33 oma_aux_q34 (by decide)
lemma oma_aux_q32 : oma_aux_Q 32 := oma_aux_step 32 2 oma_aux_f32 oma_aux_q33 (by decide)
lemma oma_aux_q31 : oma_aux_Q 31 := oma_aux_step 31 1 oma_aux_f31 oma_aux_q32 (by decide)
lemma oma_aux_q30 : oma_aux_Q 30 := oma_aux_step 30 3 oma_aux_f30 oma_aux_q31 (by decide)
lemma oma_aux_q29 : oma_aux_Q 29 := oma_aux_step 29 1 oma_aux_f29 oma_aux_q30 (by decide)
lemma oma_aux_q28 : oma_aux_Q 28 := oma_aux_step 28 2 oma_aux_f28 oma_aux_q29 (by decide)
lemma oma_aux_q27 : oma_aux_Q 27 := oma_aux_step 27 2 oma_aux_f27 oma_aux_q28 (by decide)
lemma oma_aux_q26 : oma_aux_Q 26 := oma_aux_step 26 2 oma_aux_f26 oma_aux_q27 (by decide)
lemma oma_aux_q25 : oma_aux_Q 25 := oma_aux_step 25 1 oma_aux_f25 oma_aux_q26 (by decide)
lemma oma_aux_q24 : oma_aux_Q 24 := oma_aux_step 24 3 oma_aux_f24 oma_aux_q25 (by decide)
lemma oma_aux_q23 : oma_aux_Q 23 := oma_aux_step 23 1 oma_aux_f23 oma_aux_q24 (by decide)
lemma oma_aux_q22 : oma_aux_Q 22 := oma_aux_step 22 2 oma_aux_f22 oma_aux_q23 (by decide)
lemma oma_aux_q21 : oma_aux_Q 21 := oma_aux_step 21 2 oma_aux_f21 oma_aux_q22 (by decide)
lemma oma_aux_q20 : oma_aux_Q 20 := oma_aux_step 20 2 oma_aux_f20 oma_aux_q21 (by decide)
lemma oma_aux_q19 : oma_aux_Q 19 := oma_aux_step 19 1 oma_aux_f19 oma_aux_q20 (by decide)
lemma oma_aux_q18 : oma_aux_Q 18 := oma_aux_step 18 2 oma_aux_f18 oma_aux_q19 (by decide)
lemma oma_aux_q17 : oma_aux_Q 17 := oma_aux_step 17 1 oma_aux_f17 oma_aux_q18 (by decide)
lemma oma_aux_q16 : oma_aux_Q 16 := oma_aux_step 16 1 oma_aux_f16 oma_aux_q17 (by decide)
lemma oma_aux_q15 : oma_aux_Q 15 := oma_aux_step 15 2 oma_aux_f15 oma_aux_q16 (by decide)
lemma oma_aux_q14 : oma_aux_Q 14 := oma_aux_step 14 2 oma_aux_f14 oma_aux_q15 (by decide)
lemma oma_aux_q13 : oma_aux_Q 13 := oma_aux_step 13 1 oma_aux_f13 oma_aux_q14 (by decide)
lemma oma_aux_q12 : oma_aux_Q 12 := oma_aux_step 12 2 oma_aux_f12 oma_aux_q13 (by decide)
lemma oma_aux_q11 : oma_aux_Q 11 := oma_aux_step 11 1 oma_aux_f11 oma_aux_q12 (by decide)
lemma oma_aux_q10 : oma_aux_Q 10 := oma_aux_step 10 2 oma_aux_f10 oma_aux_q11 (by decide)
lemma oma_aux_q9 : oma_aux_Q 9 := oma_aux_step 9 1 oma_aux_f9 oma_aux_q10 (by decide)
lemma oma_aux_q8 : oma_aux_Q 8 := oma_aux_step 8 2 oma_aux_f8 oma_aux_q9 (by decide)
lemma oma_aux_q7 : oma_aux_Q 7 := oma_aux_step 7 1 oma_aux_f7 oma_aux_q8 (by decide)
lemma oma_aux_q6 : oma_aux_Q 6 := oma_aux_step 6 2 oma_aux_f6 oma_aux_q7 (by decide)
lemma oma_aux_q5 : oma_aux_Q 5 := oma_aux_step 5 1 oma_aux_f5 oma_aux_q6 (by decide)
lemma oma_aux_q4 : oma_aux_Q 4 := oma_aux_step 4 1 oma_aux_f4 oma_aux_q5 (by decide)
lemma oma_aux_q3 : oma_aux_Q 3 := oma_aux_step 3 1 oma_aux_f3 oma_aux_q4 (by decide)
lemma oma_aux_q2 : oma_aux_Q 2 := oma_aux_step 2 1 oma_aux_f2 oma_aux_q3 (by decide)

theorem OMA.solution : OMA.R_oeis_a214625_R1.H1 := by
  intro n hn h2
  exact oma_aux_q2 n h2 (by omega)
