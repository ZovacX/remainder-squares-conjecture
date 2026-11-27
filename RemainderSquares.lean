import Std

/-!
# Square sums of divisor remainders

Problem posed by "pie" on Mathematics Stack Exchange, question 5152147.
https://math.stackexchange.com/q/5152147
The prime-divisor observation for x − 4 is due to commenter "lulu".
The proof below completes the argument with the witnesses 8 and 27.
It also checks all exceptions, proves that 4 and 9 suffice, and proves
that no single nontrivial square works for every input above 13.

Replay with Lean 4.33.1:  lean RemainderSquares.lean
No external packages are required.
-/

namespace RemainderSquares

/-- Sum x % d over positive divisors d of y with d ≤ bound. -/
def partialSum (x y : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => partialSum x y k + if k + 1 ∣ y then x % (k + 1) else 0

def remainderSum (x y : Nat) : Nat := partialSum x y y

def HasSquare (x : Nat) : Prop :=
  ∃ y k : Nat, 0 < y ∧ y < x ∧ 2 ≤ k ∧ remainderSum x y = k ^ 2

private def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem hasPrimeDivisor (n : Nat) (hn : 2 ≤ n) :
    ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ d, d ∣ n ∧ 1 < d ∧ d < n
    · obtain ⟨d, hd, hd1, hdn⟩ := h
      obtain ⟨p, hp, hpd⟩ := ih d hdn hd1
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩
    · refine ⟨n, ⟨hn, ?_⟩, Nat.dvd_refl n⟩
      intro d hd
      have hle := Nat.le_of_dvd (by omega : 0 < n) hd
      have hpos : d ≠ 0 := by
        intro hz
        subst d
        simp_all
      by_cases h1 : d = 1
      · exact Or.inl h1
      · exact Or.inr (by
          apply Classical.byContradiction
          intro hne
          exact h ⟨d, hd, by omega, by omega⟩)

private theorem factorCases (n : Nat) (hn : 0 < n) :
    n ∣ 36 ∨ 8 ∣ n ∨ 27 ∣ n ∨ ∃ p, Prime p ∧ 4 < p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · simp [h1]
    obtain ⟨p, hp, hpn⟩ := hasPrimeDivisor n (by omega)
    by_cases hlarge : 4 < p
    · exact Or.inr (Or.inr (Or.inr ⟨p, hp, hlarge, hpn⟩))
    have hp4 : p ≠ 4 := by
      intro he
      subst p
      have := hp.2 2 (by decide)
      omega
    have hp23 : p = 2 ∨ p = 3 := by have := hp.1; omega
    obtain ⟨k, hk⟩ := hpn
    have hkp : 0 < k := by
      cases hp23 <;> subst p <;> omega
    have hkn : k < n := by
      cases hp23 <;> subst p <;> omega
    have hkd : k ∣ n := ⟨p, by simpa [Nat.mul_comm] using hk⟩
    rcases ih k hkn hkp with h36 | h8 | h27 | ⟨q, hq, hq4, hqk⟩
    · have hk36 := Nat.le_of_dvd (by decide : 0 < 36) h36
      have tab : ∀ j : Fin 37, j.val ∣ 36 →
          ((2*j.val ∣ 36 ∨ 8 ∣ 2*j.val ∨ 27 ∣ 2*j.val) ∧
           (3*j.val ∣ 36 ∨ 8 ∣ 3*j.val ∨ 27 ∣ 3*j.val)) := by decide
      obtain ⟨a,b⟩ := tab ⟨k, by omega⟩ h36
      change (2*k ∣ 36 ∨ 8 ∣ 2*k ∨ 27 ∣ 2*k) at a
      change (3*k ∣ 36 ∨ 8 ∣ 3*k ∨ 27 ∣ 3*k) at b
      rcases hp23 with rfl | rfl <;> subst n <;> grind
    · exact Or.inr (Or.inl (Nat.dvd_trans h8 hkd))
    · exact Or.inr (Or.inr (Or.inl (Nat.dvd_trans h27 hkd)))
    · exact Or.inr (Or.inr (Or.inr ⟨q, hq, hq4, Nat.dvd_trans hqk hkd⟩))

private theorem partialCongr (x a y : Nat) (h : x % y = a % y) (k : Nat) :
    partialSum x y k = partialSum a y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [partialSum, ih]
    by_cases hd : k + 1 ∣ y
    · have e := congrArg (fun z => z % (k+1)) h
      simpa [hd, Nat.mod_mod_of_dvd _ hd] using congrArg (partialSum a y k + ·) e
    · simp [hd]

private theorem primeSum {p : Nat} (hp : Prime p) (x : Nat) :
    remainderSum x p = x % p := by
  have zero : ∀ k, k < p → partialSum x p k = 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [partialSum, ih (by omega), Nat.zero_add]
      split
      next hd =>
        rcases hp.2 (k+1) hd with h | h
        · rw [h, Nat.mod_one]
        · omega
      next => rfl
  obtain ⟨k, rfl⟩ : ∃ k, p = k+1 := ⟨p-1, by have := hp.1; omega⟩
  simp [remainderSum, partialSum, zero k (by omega), Nat.dvd_refl]

private theorem congrFour {x y : Nat} (hx : 4 ≤ x) (hd : y ∣ x-4) :
    x % y = 4 % y := by
  obtain ⟨k, hk⟩ := hd
  have h : x = 4 + y*k := by omega
  rw [h, Nat.add_mul_mod_self_left]

/-- Every admissible input has a witness whose sum is exactly 4 or 9. -/
theorem four_or_nine (x : Nat) (hx : 7 ≤ x) (hne : x ≠ 13) :
    ∃ y : Nat, 0 < y ∧ y < x ∧ (remainderSum x y = 4 ∨ remainderSum x y = 9) := by
  by_cases hs : x ≤ 40
  · have table : ∀ a : Fin 41, 7 ≤ a.val → a.val ≠ 13 →
        ∃ b : Fin 41, 0 < b.val ∧ b.val < a.val ∧
          (remainderSum a.val b.val = 4 ∨ remainderSum a.val b.val = 9) := by decide
    obtain ⟨b,hb⟩ := table ⟨x, by omega⟩ hx hne
    exact ⟨b.val, hb⟩
  rcases factorCases (x-4) (by omega) with h | h | h | ⟨p,hp,hp4,hd⟩
  · have := Nat.le_of_dvd (by decide : 0 < 36) h
    omega
  · exact ⟨8, by decide, by omega, Or.inl
        ((partialCongr x 4 8 (congrFour (by omega) h) 8).trans (by decide))⟩
  · exact ⟨27, by decide, by omega, Or.inr
        ((partialCongr x 4 27 (congrFour (by omega) h) 27).trans (by decide))⟩
  · have ple := Nat.le_of_dvd (by omega : 0 < x-4) hd
    exact ⟨p, by omega, by omega, Or.inl
        ((primeSum hp x).trans ((congrFour (by omega) hd).trans (Nat.mod_eq_of_lt hp4)))⟩

/-- The conjecture as posed, with a nontrivial square and a strictly smaller modulus. -/
theorem conjecture (x : Nat) (hx : 13 < x) : HasSquare x := by
  obtain ⟨y,hy,hyx,h | h⟩ := four_or_nine x (by omega) (by omega)
  · exact ⟨y,2,hy,hyx,by decide,h⟩
  · exact ⟨y,3,hy,hyx,by decide,h⟩

/-- On the original domain x ≥ 2, the only exceptions are 2, 3, 4, 5, 6 and 13. -/
theorem classification (x : Nat) (hx : 2 ≤ x) :
    HasSquare x ↔ 7 ≤ x ∧ x ≠ 13 := by
  constructor
  · rintro ⟨y,k,hy,hyx,hk,he⟩
    apply Classical.byContradiction
    intro hn
    have hxlt : x < 14 := by omega
    have tab : ∀ a b : Fin 14, (a.val < 7 ∨ a.val = 13) → b.val < a.val →
        remainderSum a.val b.val < 9 ∧ remainderSum a.val b.val ≠ 4 := by decide
    obtain ⟨hlt,h4⟩ := tab ⟨x,hxlt⟩ ⟨y,by omega⟩ (by change x < 7 ∨ x = 13; omega) hyx
    change remainderSum x y < 9 at hlt
    change remainderSum x y ≠ 4 at h4
    by_cases he2 : k = 2
    · subst k; exact h4 he
    · have hk3 : 3 ≤ k := by omega
      have h9 := Nat.mul_le_mul hk3 hk3
      simp only [← Nat.pow_two] at h9
      omega
  · rintro ⟨h7,h13⟩
    obtain ⟨y,hy,hyx,h | h⟩ := four_or_nine x h7 h13
    · exact ⟨y,2,hy,hyx,by decide,h⟩
    · exact ⟨y,3,hy,hyx,by decide,h⟩

/-- Two square values are necessary: 14 forces 4, and 85 rules out 4. -/
theorem no_single_square :
    ¬ ∃ k : Nat, 2 ≤ k ∧ ∀ x : Nat, 13 < x →
        ∃ y : Nat, 0 < y ∧ y < x ∧ remainderSum x y = k ^ 2 := by
  rintro ⟨k, hk, h⟩
  obtain ⟨a, _, ha, ea⟩ := h 14 (by decide)
  have small : ∀ j : Fin 14, remainderSum 14 j.val < 9 := by decide
  have lt9 : remainderSum 14 a < 9 := small ⟨a, ha⟩
  have k2 : k = 2 := by
    apply Classical.byContradiction
    intro hk2
    have hk3 : 3 ≤ k := by omega
    have bound := Nat.mul_le_mul hk3 hk3
    simp only [← Nat.pow_two] at bound
    omega
  subst k
  obtain ⟨b, _, hb, eb⟩ := h 85 (by decide)
  have excludesFour : ∀ j : Fin 85, remainderSum 85 j.val ≠ 4 := by decide
  exact excludesFour ⟨b, hb⟩ eb

end RemainderSquares

#print axioms RemainderSquares.four_or_nine
#print axioms RemainderSquares.conjecture
#print axioms RemainderSquares.classification
#print axioms RemainderSquares.no_single_square
