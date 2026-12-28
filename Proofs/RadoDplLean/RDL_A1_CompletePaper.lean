import Mathlib

/-!
# Extending Rado Colorings by One Point

Alex Chengyu Li, *Distance Pairs and Compression in Lean 4* (December 2026).
This self-contained development follows the notation of the companion modules
Basic, LowerBound, OnePoint, OmittedPairs and DPLStructure. The ten appendix
results are indexed by P1–P10 below. The final export is `rdl_main`.

All intervals start at one. A coloring is total, but only the indicated
interval constrains its values. Repeated coordinates are allowed.
-/

namespace Proofs.RadoDplLean.RDL_A1

/-! ## §1. Triples, colorings and the lower bound -/

def IsRadoTriple (b x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x + b * y = b * z

def IsValidColoring (n k : ℕ) (χ : ℕ → ℕ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ n → χ m < k

def HasMonoSolution (b n : ℕ) (χ : ℕ → ℕ) : Prop :=
  ∃ x y z, x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ IsRadoTriple b x y z ∧
    χ x = χ y ∧ χ y = χ z

def AvoidsMonoSolution (b n : ℕ) (χ : ℕ → ℕ) : Prop :=
  ¬ HasMonoSolution b n χ

def RadoNumberAtLeast (b k N : ℕ) : Prop :=
  ∃ χ, IsValidColoring (N - 1) k χ ∧ AvoidsMonoSolution b (N - 1) χ

def RadoNumberAtMost (b k N : ℕ) : Prop :=
  ∀ χ, IsValidColoring N k χ → HasMonoSolution b N χ

def IsRadoNumber (b k N : ℕ) : Prop :=
  RadoNumberAtLeast b k N ∧ RadoNumberAtMost b k N

def ColorClass (n : ℕ) (χ : ℕ → ℕ) (c : ℕ) : Set ℕ :=
  {x | 1 ≤ x ∧ x ≤ n ∧ χ x = c}

theorem IsValidColoring.restrict {n m k : ℕ} {χ : ℕ → ℕ}
    (h : IsValidColoring n k χ) (hm : m ≤ n) : IsValidColoring m k χ :=
  fun i hi hi' => h i hi (hi'.trans hm)

theorem AvoidsMonoSolution.restrict {b n m : ℕ} {χ : ℕ → ℕ}
    (h : AvoidsMonoSolution b n χ) (hm : m ≤ n) : AvoidsMonoSolution b m χ := by
  rintro ⟨x, y, z, hx, hy, hz, ht, u, v⟩
  exact h ⟨x, y, z, hx.trans hm, hy.trans hm, hz.trans hm, ht, u, v⟩

theorem rado_triple_characterization {b : ℕ} (hb : 1 ≤ b) {x y z : ℕ} :
    IsRadoTriple b x y z ↔ 1 ≤ y ∧ ∃ d, 1 ≤ d ∧ x = b * d ∧ z = d + y := by
  constructor
  · rintro ⟨hx, hy, _, he⟩
    have hlt : y < z := Nat.lt_of_mul_lt_mul_left (show b * y < b * z by omega)
    refine ⟨hy, z - y, by omega, ?_, by omega⟩
    rw [Nat.mul_sub]
    omega
  · rintro ⟨hy, d, hd, rfl, rfl⟩
    exact ⟨Nat.mul_pos hb hd, hy, by omega, (Nat.mul_add b d y).symm⟩

theorem mono_solution_characterization {b n : ℕ} (hb : 1 ≤ b) (χ : ℕ → ℕ) :
    HasMonoSolution b n χ ↔
    ∃ d y, 1 ≤ d ∧ 1 ≤ y ∧ b * d ≤ n ∧ y ≤ n ∧ d + y ≤ n ∧
      χ (b * d) = χ y ∧ χ y = χ (d + y) := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, ht, u, v⟩
    obtain ⟨hp, d, hd, rfl, rfl⟩ := (rado_triple_characterization hb).mp ht
    exact ⟨d, y, hd, hp, hx, hy, hz, u, v⟩
  · rintro ⟨d, y, hd, hp, hx, hy, hz, u, v⟩
    exact ⟨_, _, _, hx, hy, hz, (rado_triple_characterization hb).mpr
      ⟨hp, d, hd, rfl, rfl⟩, u, v⟩

/-- At positive inputs this counts successive exact divisions by the base.
We use zero outside the range `2 ≤ b`, `0 < n`. -/
def bAdicVal (b n : ℕ) : ℕ :=
  if h : 2 ≤ b ∧ 0 < n ∧ b ∣ n then
    have : n / b < n := Nat.div_lt_self h.2.1 h.1
    1 + bAdicVal b (n / b)
  else 0
  termination_by n

theorem bAdicVal_b_mul (b n : ℕ) (hb : 2 ≤ b) (hn : 0 < n) :
    bAdicVal b (b * n) = 1 + bAdicVal b n := by
  have hp : 0 < b := by omega
  rw [bAdicVal, dite_eq_left ⟨hb, Nat.mul_pos hp hn, dvd_mul_right b n⟩]
  change 1 + bAdicVal b (b * n / b) = _
  rw [Nat.mul_div_cancel_left n hp]

/-- The defining maximality criterion works for composite bases as well. -/
theorem pow_dvd_iff_le_bAdicVal {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (i : ℕ) :
    b ^ i ∣ n ↔ i ≤ bAdicVal b n := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    by_cases h : b ∣ n
    · obtain ⟨m, rfl⟩ := h
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      rw [pow_succ', bAdicVal_b_mul b m hb hm, Nat.add_comm 1, Nat.succ_le_succ_iff,
        ← ih hm]
      constructor
      · rintro ⟨t, ht⟩
        rw [Nat.mul_assoc] at ht
        exact ⟨t, Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) ht⟩
      · exact fun hd => Nat.mul_dvd_mul_left b hd
    · have hv : bAdicVal b n = 0 := by
        rw [bAdicVal, dite_eq_right (fun hc => h hc.2.2)]
      rw [hv]
      exact iff_of_false (fun hd => h (dvd_trans (dvd_pow_self _ i.succ_ne_zero) hd))
        (by omega)

theorem bAdicVal_eq_iff {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (i : ℕ) :
    bAdicVal b n = i ↔ b ^ i ∣ n ∧ ¬ b ^ (i + 1) ∣ n := by
  rw [pow_dvd_iff_le_bAdicVal hb hn, pow_dvd_iff_le_bAdicVal hb hn]
  omega

theorem bAdicVal_lt_pow (b k n : ℕ) (hb : 2 ≤ b) (hn : 0 < n) (h : n < b ^ k) :
    bAdicVal b n < k := by
  by_contra! hle
  exact h.not_ge (Nat.le_of_dvd hn ((pow_dvd_iff_le_bAdicVal hb hn k).mpr hle))

theorem bAdicVal_one {b : ℕ} (hb : 2 ≤ b) : bAdicVal b 1 = 0 := by
  have h := bAdicVal_lt_pow b 1 1 hb (by decide) (by rw [pow_one]; omega)
  omega

theorem bAdicVal_b_pow_mul_unit {b : ℕ} (hb : 2 ≤ b) {u : ℕ}
    (hu : 0 < u) (hv : bAdicVal b u = 0) (i : ℕ) :
    bAdicVal b (b ^ i * u) = i := by
  induction i with
  | zero => simpa using hv
  | succ i ih =>
    have hp : 0 < b ^ i * u := Nat.mul_pos (Nat.pow_pos (by omega)) hu
    rw [pow_succ', Nat.mul_assoc, bAdicVal_b_mul _ _ hb hp, ih, Nat.add_comm]

theorem bAdicVal_pow {b : ℕ} (hb : 2 ≤ b) (i : ℕ) : bAdicVal b (b ^ i) = i := by
  simpa using bAdicVal_b_pow_mul_unit hb (by decide : 0 < 1) (bAdicVal_one hb) i

theorem bAdicVal_eq_iff_factorization {b : ℕ} (hb : 2 ≤ b) {n : ℕ}
    (hn : 0 < n) (i : ℕ) :
    bAdicVal b n = i ↔ ∃ u, 0 < u ∧ bAdicVal b u = 0 ∧ n = b ^ i * u := by
  constructor
  · intro hv
    obtain ⟨⟨u, rfl⟩, hnd⟩ := (bAdicVal_eq_iff hb hn i).mp hv
    have hu : 0 < u := Nat.pos_of_mul_pos_left hn
    refine ⟨u, hu, (bAdicVal_eq_iff hb hu 0).mpr ⟨by simp, ?_⟩, rfl⟩
    rw [pow_one]
    intro hd
    rw [pow_succ] at hnd
    exact hnd (Nat.mul_dvd_mul_left _ hd)
  · rintro ⟨u, hu, hv, rfl⟩
    exact bAdicVal_b_pow_mul_unit hb hu hv i

/-- If the orders differ, the smaller order survives addition. -/
theorem bAdicVal_add_of_lt (b y d : ℕ) (hb : 2 ≤ b)
    (hy : 0 < y) (hd : 0 < d) (hlt : bAdicVal b d < bAdicVal b y) :
    bAdicVal b (y + d) = bAdicVal b d := by
  obtain ⟨hd₁, hd₂⟩ := (bAdicVal_eq_iff hb hd _).mp rfl
  have hy₁ := (pow_dvd_iff_le_bAdicVal hb hy _).mpr hlt.le
  have hy₂ := (pow_dvd_iff_le_bAdicVal hb hy (bAdicVal b d + 1)).mpr hlt
  refine (bAdicVal_eq_iff hb (by omega : 0 < y + d) _).mpr ⟨dvd_add hy₁ hd₁, ?_⟩
  intro hs
  exact hd₂ (by simpa using Nat.dvd_sub hs hy₂)

theorem bAdicVal_avoidsMono {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    AvoidsMonoSolution b n (bAdicVal b) := by
  intro hm
  obtain ⟨d, y, hd, hy, _, _, _, u, v⟩ :=
    (mono_solution_characterization (by omega : 1 ≤ b) _).mp hm
  rw [bAdicVal_b_mul _ _ hb hd] at u
  rw [Nat.add_comm, bAdicVal_add_of_lt b y d hb hy hd (by omega)] at v
  omega

theorem bAdicVal_isValidColoring {b k : ℕ} (hb : 2 ≤ b) :
    IsValidColoring (b ^ k - 1) k (bAdicVal b) := by
  intro n hn hn'
  exact bAdicVal_lt_pow b k n hb hn (by omega)

/-- The valuation coloring of Chang, De Loera and Wesley. -/
theorem thm_lower (b k : ℕ) (hb : 2 ≤ b) (_hk : 1 ≤ k) :
    RadoNumberAtLeast b k (b ^ k) :=
  ⟨bAdicVal b, bAdicVal_isValidColoring hb, bAdicVal_avoidsMono hb _⟩

theorem exact_iff_upper {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    IsRadoNumber b k (b ^ k) ↔ RadoNumberAtMost b k (b ^ k) :=
  ⟨And.right, fun hu => ⟨thm_lower b k hb hk, hu⟩⟩

/-! ## §2. The three obstructions at a general endpoint -/

/-- Event A uses the entire prefix, including positions above `2 * D`. -/
def PairAt (N D : ℕ) (χ : ℕ → ℕ) (c : ℕ) : Prop :=
  ∃ j, 1 ≤ j ∧ j + D ≤ N - 1 ∧ χ j = c ∧ χ (j + D) = c

/-- In order, the disjuncts are A, B and L. The last one repeats the endpoint. -/
def TopBlock (b D : ℕ) (χ : ℕ → ℕ) (c : ℕ) : Prop :=
  PairAt (b * D) D χ c ∨
  (∃ d, 1 ≤ d ∧ d < D ∧ χ (b * d) = c ∧ χ (b * D - d) = c) ∨
  χ (b * D - D) = c

def BlocksAll (b k D : ℕ) : Prop :=
  ∀ χ, IsValidColoring (b * D - 1) k χ → AvoidsMonoSolution b (b * D - 1) χ →
    ∀ c, c < k → TopBlock b D χ c

def extendAt (N c : ℕ) (χ : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = N then c else χ i

theorem extendAt_old {N i : ℕ} (c : ℕ) (χ : ℕ → ℕ) (hi : i < N) :
    extendAt N c χ i = χ i :=
  ite_eq_right hi.ne

theorem extendAt_top (N c : ℕ) (χ : ℕ → ℕ) : extendAt N c χ N = c :=
  ite_eq_left rfl

theorem extendAt_valid {N c k : ℕ} {χ : ℕ → ℕ}
    (hv : IsValidColoring (N - 1) k χ) (hc : c < k) :
    IsValidColoring N k (extendAt N c χ) := by
  intro i hi hn
  rcases hn.eq_or_lt with rfl | hlt
  · rw [extendAt_top]
    exact hc
  · rw [extendAt_old _ _ hlt]
    exact hv i hi (by omega)

private theorem inside_top {b D : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ D) : D < b * D := by
  have := Nat.mul_le_mul_right D hb
  omega

private theorem power_top {b k : ℕ} (hk : 1 ≤ k) : b ^ k = b * b ^ (k - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']

/-- P1 with two maps. Only agreement on the positive old positions is needed. -/
theorem one_point_test_extension {b D c : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ D)
    (χ χ' : ℕ → ℕ) (ha : AvoidsMonoSolution b (b * D - 1) χ)
    (old : ∀ i, 1 ≤ i → i < b * D → χ' i = χ i) (top : χ' (b * D) = c) :
    HasMonoSolution b (b * D) χ' ↔ TopBlock b D χ c := by
  have hp : 1 ≤ b := by omega
  have big := inside_top hb hd
  rw [mono_solution_characterization hp]
  constructor
  · rintro ⟨d, y, hd', hy, hx, _, hz, u, v⟩
    rw [old y hy (by omega)] at u v
    rcases hx.eq_or_lt with eq | lt
    · have he := Nat.eq_of_mul_eq_mul_left hp eq
      subst d
      rw [top] at u
      rcases hz.eq_or_lt with h | h
      · right
        right
        rw [show b * D - D = y by omega]
        exact u.symm
      · rw [old _ (by omega) h] at v
        exact Or.inl ⟨y, hy, by omega, u.symm, by rw [Nat.add_comm, ← v, ← u]⟩
    · rw [old _ (Nat.mul_pos hp hd') lt] at u
      rcases hz.eq_or_lt with h | h
      · rw [h, top] at v
        exact Or.inr (Or.inl ⟨d, hd', Nat.lt_of_mul_lt_mul_left lt, u.trans v,
          by rw [show b * D - d = y by omega]; exact v⟩)
      · rw [old _ (by omega) h] at v
        exact (ha ((mono_solution_characterization hp χ).mpr
          ⟨d, y, hd', hy, by omega, by omega, by omega, u, v⟩)).elim
  · rintro (⟨j, hj, hj', u, v⟩ | ⟨d, h₁, h₂, u, v⟩ | hl)
    · refine ⟨D, j, hd, hj, le_rfl, by omega, by omega, ?_, ?_⟩
      · rw [top, old _ hj (by omega), u]
      · rw [Nat.add_comm, old _ hj (by omega), old _ (by omega) (by omega), u, v]
    · have hx := Nat.mul_lt_mul_of_pos_left h₂ hp
      have hy := old (b * D - d) (by omega) (by omega)
      refine ⟨d, b * D - d, h₁, by omega, hx.le, by omega, by omega, ?_, ?_⟩
      · rw [old _ (Nat.mul_pos hp h₁) hx, hy, u, v]
      · rw [show d + (b * D - d) = b * D by omega, top, hy, v]
    · have hy := old (b * D - D) (by omega) (by omega)
      refine ⟨D, b * D - D, hd, by omega, le_rfl, by omega, by omega, ?_, ?_⟩
      · rw [top, hy, hl]
      · rw [show D + (b * D - D) = b * D by omega, top, hy, hl]

/-- P1 (Proposition 1), with the proposed color read at the endpoint. -/
theorem one_point_test {b D : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ D)
    (χ : ℕ → ℕ) (ha : AvoidsMonoSolution b (b * D - 1) χ) :
    HasMonoSolution b (b * D) χ ↔ TopBlock b D χ (χ (b * D)) :=
  one_point_test_extension hb hd χ χ ha (fun _ _ _ => rfl) rfl

/-- P2. Each proposed color is tested on exactly the same prefix. -/
theorem upper_iff_blocks {b D k : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ D) :
    RadoNumberAtMost b k (b * D) ↔ BlocksAll b k D := by
  constructor
  · intro hu χ hv ha c hc
    exact (one_point_test_extension hb hd χ (extendAt (b * D) c χ) ha
      (fun _ _ h => extendAt_old _ _ h) (extendAt_top _ _ _)).mp
      (hu _ (extendAt_valid hv hc))
  · intro hall χ hv
    by_contra h
    have ha := AvoidsMonoSolution.restrict h (Nat.sub_le _ 1)
    exact h ((one_point_test hb hd χ ha).mpr
      (hall χ (hv.restrict (Nat.sub_le _ 1)) ha _ (hv _ (Nat.mul_pos (by omega) hd) le_rfl)))

/-- At level one the repeated-endpoint obstruction alone suffices. -/
theorem rado_upper_one (b : ℕ) (hb : 2 ≤ b) : RadoNumberAtMost b 1 b := by
  have hu : BlocksAll b 1 1 := by
    intro χ hv _ c hc
    right
    right
    have h := hv (b * 1 - 1) (by omega) le_rfl
    omega
  simpa using (upper_iff_blocks hb (by decide : 1 ≤ 1)).mpr hu

theorem thm_k1 (b : ℕ) (hb : 2 ≤ b) : IsRadoNumber b 1 b :=
  ⟨by simpa using thm_lower b 1 hb le_rfl, rado_upper_one b hb⟩

/-! ## §3. Distance pairs -/

/-- DPP quantifies over all palette labels, whether used or unused. -/
def DistancePairProperty (b k : ℕ) : Prop :=
  ∀ χ, IsValidColoring (b ^ k - 1) k χ → AvoidsMonoSolution b (b ^ k - 1) χ →
    ∀ c, c < k → PairAt (b ^ k) (b ^ (k - 1)) χ c

/-- In the binary valuation coloring the highest class is a singleton. -/
theorem binary_top_color (k : ℕ) (hk : 1 ≤ k) :
    ColorClass (2 ^ k - 1) (bAdicVal 2) (k - 1) = {2 ^ (k - 1)} := by
  have hp : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
  rw [power_top hk]
  ext n
  change (1 ≤ n ∧ n ≤ 2 * 2 ^ (k - 1) - 1 ∧ bAdicVal 2 n = k - 1) ↔ n = 2 ^ (k - 1)
  constructor
  · rintro ⟨hn, hn', hv⟩
    obtain ⟨u, hu, _, he⟩ := (bAdicVal_eq_iff_factorization le_rfl hn _).mp hv
    have hu' : u < 2 := by
      refine Nat.lt_of_mul_lt_mul_left (show 2 ^ (k - 1) * u < 2 ^ (k - 1) * 2 from ?_)
      rw [← he, Nat.mul_comm _ 2]
      omega
    rw [he, show u = 1 by omega, Nat.mul_one]
  · rintro rfl
    exact ⟨hp, by omega, bAdicVal_pow le_rfl _⟩

theorem binary_dpp_witness (k : ℕ) (hk : 1 ≤ k) :
    IsValidColoring (2 ^ k - 1) k (bAdicVal 2) ∧
    AvoidsMonoSolution 2 (2 ^ k - 1) (bAdicVal 2) ∧
    ¬ PairAt (2 ^ k) (2 ^ (k - 1)) (bAdicVal 2) (k - 1) := by
  refine ⟨bAdicVal_isValidColoring le_rfl, bAdicVal_avoidsMono le_rfl _, ?_⟩
  rintro ⟨j, hj, hn, hv, _⟩
  have h : j ∈ ColorClass (2 ^ k - 1) (bAdicVal 2) (k - 1) :=
    ⟨hj, (Nat.le_add_right _ _).trans hn, hv⟩
  rw [binary_top_color k hk, Set.mem_singleton_iff] at h
  rw [power_top hk] at hn
  omega

/-- P3 (Proposition 2). This includes the one-point prefix at level one. -/
theorem binary_dpp_fails (k : ℕ) (hk : 1 ≤ k) : ¬ DistancePairProperty 2 k := by
  obtain ⟨hv, ha, hno⟩ := binary_dpp_witness k hk
  exact fun h => hno (h _ hv ha (k - 1) (by omega))

/-- The two points in each window have the same image. -/
def DPWindowOf (D n : ℕ) : ℕ := if n ≤ D then n else n - D

/-- P8. Without a complete window, folding the upper half down is injective. -/
theorem dpl_pigeonhole (D : ℕ) (_hD : 1 ≤ D) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ 2 * D) (hcard : D + 1 ≤ S.card) :
    ∃ r, 1 ≤ r ∧ r ≤ D ∧ r ∈ S ∧ r + D ∈ S := by
  by_contra hno
  have hsub : S.image (DPWindowOf D) ⊆ Finset.Icc 1 D := by
    intro r hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    have := hS n hn
    rw [Finset.mem_Icc, DPWindowOf]
    split <;> omega
  have hinj : Set.InjOn (DPWindowOf D) ↑S := by
    intro x hx y hy he
    have h₁ := hS x hx
    have h₂ := hS y hy
    unfold DPWindowOf at he
    split_ifs at he with a b
    · exact he
    · exact (hno ⟨x, h₁.1, a, hx, by rwa [show x + D = y by omega]⟩).elim
    · exact (hno ⟨y, h₂.1, by omega, hy, by rwa [show y + D = x by omega]⟩).elim
    · omega
  have bound := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at bound
  omega

/-- The color at `b * D` occupies at most half of the first `2 * D` places. -/
theorem dpl_class_bound {b n D : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ D) (ht : b * D ≤ n)
    (χ : ℕ → ℕ) (ha : AvoidsMonoSolution b n χ) :
    ((Finset.Icc 1 (2 * D)).filter fun i => χ i = χ (b * D)).card ≤ D := by
  by_contra! h
  have hwin := (Nat.mul_le_mul_right D hb).trans ht
  obtain ⟨r, hr, hr', u, v⟩ := dpl_pigeonhole D hd
    ((Finset.Icc 1 (2 * D)).filter fun i => χ i = χ (b * D))
    (fun _ hi => Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1) h
  have hu := (Finset.mem_filter.mp u).2
  have hv := (Finset.mem_filter.mp v).2
  exact ha ((mono_solution_characterization (by omega : 1 ≤ b) χ).mpr
    ⟨D, r, hd, hr, ht, by omega, by omega, hu.symm, by rw [Nat.add_comm]; exact hu.trans hv.symm⟩)

private theorem solution_of_top_pair {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    {χ : ℕ → ℕ} (h : PairAt (b ^ k) (b ^ (k - 1)) χ (χ (b ^ k))) :
    HasMonoSolution b (b ^ k) χ := by
  obtain ⟨j, hj, hn, u, v⟩ := h
  have e := power_top (b := b) hk
  have hd : 0 < b ^ (k - 1) := Nat.pow_pos (by omega)
  exact (mono_solution_characterization (by omega : 1 ≤ b) χ).mpr
    ⟨_, j, hd, hj, e.ge, by omega, by omega, by rw [← e, u],
      by rw [Nat.add_comm]; exact u.trans v.symm⟩

/-- P9. Only the pair for the actual top color is used. -/
theorem dpl_implies_rado_upper (b k : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (h : DistancePairProperty b k) : RadoNumberAtMost b k (b ^ k) := by
  intro χ hv
  by_contra ha
  have hp := Nat.sub_le (b ^ k) 1
  exact ha (solution_of_top_pair hb hk (h χ (hv.restrict hp)
    (AvoidsMonoSolution.restrict ha hp) _ (hv _ (Nat.pow_pos (by omega)) le_rfl)))

/-! ## §4. Omitted labels and compression -/

/-- Omission on the first `M` positive multiples of `b`. -/
def OmittedOn (b M : ℕ) (χ : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ d, 1 ≤ d → d ≤ M → χ (b * d) ≠ c

/-- Pₖ tests only the old multiples on an avoiding prefix. -/
def CompressionHyp (b k : ℕ) : Prop :=
  ∀ χ, IsValidColoring (b ^ k - 1) k χ → AvoidsMonoSolution b (b ^ k - 1) χ →
    ∃ c, c < k ∧ OmittedOn b (b ^ (k - 1) - 1) χ c

/-- Qₖ asks for pairs only for those palette colors omitted on the old multiples. -/
def OmittedPairHyp (b k : ℕ) : Prop :=
  ∀ χ, IsValidColoring (b ^ k - 1) k χ → AvoidsMonoSolution b (b ^ k - 1) χ →
    ∀ c, c < k → OmittedOn b (b ^ (k - 1) - 1) χ c →
      PairAt (b ^ k) (b ^ (k - 1)) χ c

/-- Cₖ tests full colorings and includes the last multiple. -/
def CascadeCompressionHyp (b k : ℕ) : Prop :=
  ∀ χ, IsValidColoring (b ^ k) k χ → AvoidsMonoSolution b (b ^ k) χ →
    ∃ c, c < k ∧ OmittedOn b (b ^ (k - 1)) χ c

/-- P4 (Lemma 3). If `D = b * t`, even the repeated-endpoint test uses
an old multiple, namely `b * (D - t)`. -/
theorem omitted_block_iff_pair {b D c : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ D)
    (div : b ∣ D) (χ : ℕ → ℕ) (miss : OmittedOn b (D - 1) χ c) :
    TopBlock b D χ c ↔ PairAt (b * D) D χ c := by
  obtain ⟨t, ht⟩ := div
  have hp : 1 ≤ t := Nat.pos_of_mul_pos_left (ht ▸ hd : 0 < b * t)
  have lt : t < D := ht.symm ▸ inside_top hb hp
  constructor
  · rintro (h | ⟨d, h₁, h₂, h₃, _⟩ | h)
    · exact h
    · exact (miss d h₁ (by omega) h₃).elim
    · have e : b * (D - t) = b * D - D := by rw [Nat.mul_sub, ← ht]
      exact (miss (D - t) (by omega) (by omega) (by rw [e]; exact h)).elim
  · exact Or.inl

/-- P5. Necessity needs neither the previous upper bound nor compression. -/
theorem upper_implies_omitted_pairs {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hu : RadoNumberAtMost b k (b ^ k)) : OmittedPairHyp b k := by
  have hd : 1 ≤ b ^ (k - 1) := Nat.pow_pos (by omega)
  have div : b ∣ b ^ (k - 1) := dvd_pow_self _ (by omega)
  intro χ hv ha c hc miss
  rw [power_top (by omega : 1 ≤ k)] at hu hv ha ⊢
  exact (omitted_block_iff_pair hb hd div χ miss).mp
    ((upper_iff_blocks hb hd).mp hu χ hv ha c hc)

/-- P6. The omitted label cannot reappear at the top. -/
theorem keep_omission {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hPrefix : CompressionHyp b k) (pairs : OmittedPairHyp b k) :
    CascadeCompressionHyp b k := by
  intro χ hv ha
  have pv := hv.restrict (Nat.sub_le _ 1)
  have pa := ha.restrict (Nat.sub_le _ 1)
  obtain ⟨c, hc, miss⟩ := hPrefix χ pv pa
  refine ⟨c, hc, ?_⟩
  intro d hd hd'
  rcases hd'.eq_or_lt with eq | lt
  · subst d
    intro same
    have e : χ (b ^ k) = c := by rw [power_top (by omega : 1 ≤ k), same]
    apply ha
    apply solution_of_top_pair hb (by omega : 1 ≤ k)
    rw [e]
    exact pairs χ pv pa c hc miss
  · exact miss d hd (by omega)

/-- Delete a label, preserving the order of all remaining labels. -/
def skipColor (c a : ℕ) : ℕ := if a < c then a else a - 1

theorem skipColor_inj {c a a' : ℕ} (ha : a ≠ c) (ha' : a' ≠ c)
    (he : skipColor c a = skipColor c a') : a = a' := by
  unfold skipColor at he
  split_ifs at he <;> omega

theorem skipColor_lt {c a k : ℕ} (hc : c < k) (ha : a < k) (hne : a ≠ c) :
    skipColor c a < k - 1 := by
  unfold skipColor
  split <;> omega

theorem relabel_omitted_color {n k c : ℕ} (hc : c < k) (χ : ℕ → ℕ)
    (hv : IsValidColoring n k χ) (miss : ∀ m, 1 ≤ m → m ≤ n → χ m ≠ c) :
    IsValidColoring n (k - 1) (fun m => skipColor c (χ m)) ∧
    (∀ b, AvoidsMonoSolution b n χ → AvoidsMonoSolution b n (fun m => skipColor c (χ m))) := by
  refine ⟨fun m hm hn => skipColor_lt hc (hv m hm hn) (miss m hm hn), ?_⟩
  rintro b ha ⟨x, y, z, hx, hy, hz, ht, u, v⟩
  have nx := miss x ht.1 hx
  have ny := miss y ht.2.1 hy
  have nz := miss z ht.2.2.1 hz
  exact ha ⟨x, y, z, hx, hy, hz, ht, skipColor_inj nx ny u, skipColor_inj ny nz v⟩

/-- A solution downstairs would scale to one upstairs, even with repeated entries. -/
theorem multiples_subcoloring_valid {b D n k : ℕ} (hb : 2 ≤ b) (ht : b * D ≤ n)
    (χ : ℕ → ℕ) (hv : IsValidColoring n k χ) (ha : AvoidsMonoSolution b n χ) :
    IsValidColoring D k (fun d => χ (b * d)) ∧
    AvoidsMonoSolution b D (fun d => χ (b * d)) := by
  have hp : 0 < b := by omega
  have bound {d : ℕ} (hd : d ≤ D) : b * d ≤ n := (Nat.mul_le_mul_left b hd).trans ht
  refine ⟨fun d hd hd' => hv _ (Nat.mul_pos hp hd) (bound hd'), ?_⟩
  rintro ⟨x, y, z, hx, hy, hz, ⟨px, py, pz, he⟩, u, v⟩
  exact ha ⟨_, _, _, bound hx, bound hy, bound hz,
    ⟨Nat.mul_pos hp px, Nat.mul_pos hp py, Nat.mul_pos hp pz, by rw [← Nat.mul_add, he]⟩, u, v⟩

theorem cascade_step (b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k)
    (previous : RadoNumberAtMost b (k - 1) (b ^ (k - 1)))
    (full : CascadeCompressionHyp b k) : RadoNumberAtMost b k (b ^ k) := by
  intro χ hv
  by_contra ha
  obtain ⟨c, hc, miss⟩ := full χ hv ha
  have ht := (power_top (b := b) (by omega : 1 ≤ k)).ge
  obtain ⟨sv, sa⟩ := multiples_subcoloring_valid hb ht χ hv ha
  obtain ⟨rv, ra⟩ := relabel_omitted_color hc _ sv miss
  exact ra b sa (previous _ rv)

/-- P7 (Theorem 4). Both induction inputs are visible in the type. -/
theorem exact_iff_omitted_pairs {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (previous : RadoNumberAtMost b (k - 1) (b ^ (k - 1))) (hPrefix : CompressionHyp b k) :
    IsRadoNumber b k (b ^ k) ↔ OmittedPairHyp b k := by
  rw [exact_iff_upper hb (by omega : 1 ≤ k)]
  exact ⟨upper_implies_omitted_pairs hb hk,
    fun pairs => cascade_step b k hb hk previous (keep_omission hb hk hPrefix pairs)⟩

/-- P10 (Corollary 5). In the reverse direction there is no avoiding full coloring. -/
theorem cascade_compression_iff_upper_bound (b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k)
    (previous : RadoNumberAtMost b (k - 1) (b ^ (k - 1))) :
    CascadeCompressionHyp b k ↔ RadoNumberAtMost b k (b ^ k) :=
  ⟨cascade_step b k hb hk previous, fun hu χ hv ha => (ha (hu χ hv)).elim⟩

/-! ### Two consequences of relabeling and descent -/

/-- Under the preceding bound even the first `D` positions use the entire palette. -/
theorem prefix_uses_every_color {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (previous : RadoNumberAtMost b (k - 1) (b ^ (k - 1)))
    (χ : ℕ → ℕ) (hv : IsValidColoring (b ^ k - 1) k χ)
    (ha : AvoidsMonoSolution b (b ^ k - 1) χ) (c : ℕ) (hc : c < k) :
    (ColorClass (b ^ (k - 1)) χ c).Nonempty := by
  have hsub : b ^ (k - 1) ≤ b ^ k - 1 := by
    rw [power_top (by omega : 1 ≤ k)]
    have := inside_top hb (show 1 ≤ b ^ (k - 1) from Nat.pow_pos (by omega))
    omega
  by_contra he
  have miss : ∀ m, 1 ≤ m → m ≤ b ^ (k - 1) → χ m ≠ c :=
    fun m hm hn eq => he ⟨m, hm, hn, eq⟩
  obtain ⟨rv, ra⟩ := relabel_omitted_color hc χ (hv.restrict hsub) miss
  exact ra b (ha.restrict hsub) (previous _ rv)

/-- The short-window test quantifies only over nonempty classes, with `j ≤ D`. -/
def ShortWindowTest (b k : ℕ) : Prop :=
  ∀ χ, IsValidColoring (b ^ k - 1) k χ → AvoidsMonoSolution b (b ^ k - 1) χ →
    ∀ c, c < k → (ColorClass (b ^ k - 1) χ c).Nonempty →
      ∃ j, 1 ≤ j ∧ j ≤ b ^ (k - 1) ∧ χ j = c ∧ χ (j + b ^ (k - 1)) = c

theorem short_window_implies_dpp {b k : ℕ} (hb : 3 ≤ b) (hk : 2 ≤ k)
    (previous : RadoNumberAtMost b (k - 1) (b ^ (k - 1)))
    (short : ShortWindowTest b k) : DistancePairProperty b k := by
  have fits : 2 * b ^ (k - 1) ≤ b ^ k - 1 := by
    rw [power_top (by omega : 1 ≤ k)]
    have := Nat.mul_le_mul_right (b ^ (k - 1)) hb
    have hp : 0 < b ^ (k - 1) := Nat.pow_pos (by omega)
    omega
  intro χ hv ha c hc
  obtain ⟨i, hi, hn, he⟩ := prefix_uses_every_color (by omega) hk previous χ hv ha c hc
  obtain ⟨j, hj, hj', u, v⟩ := short χ hv ha c hc ⟨i, hi, by omega, he⟩
  exact ⟨j, hj, by omega, u, v⟩

theorem thm_cascade_matching (b : ℕ) (hb : 2 ≤ b) (k : ℕ) (hk : 1 ≤ k)
    (full : ∀ j, 2 ≤ j → j ≤ k → CascadeCompressionHyp b j) :
    RadoNumberAtMost b k (b ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using rado_upper_one b hb
  | succ k hk ih =>
    exact cascade_step b (k + 1) hb (by omega)
      (ih (fun j hj h => full j hj (by omega))) (full _ (by omega) le_rfl)

/-- If an upper bound fails for the first time, compression fails at that level. -/
theorem first_failure {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (earlier : ∀ j, 1 ≤ j → j < k → RadoNumberAtMost b j (b ^ j))
    (fails : ¬ RadoNumberAtMost b k (b ^ k)) :
    2 ≤ k ∧ ¬ CascadeCompressionHyp b k := by
  have hk' : 2 ≤ k := by
    by_contra! h
    have e : k = 1 := by omega
    exact fails (by simpa [e] using rado_upper_one b hb)
  exact ⟨hk', fun full => fails (cascade_step b k hb hk'
    (earlier _ (by omega) (by omega)) full)⟩

/-! ## §§1 and 4. Red, blue, red -/

def redBlueRed (i : ℕ) : ℕ := if i = 2 then 1 else 0

theorem binary_triples_three (x y z : ℕ) :
    (x ≤ 3 ∧ y ≤ 3 ∧ z ≤ 3 ∧ IsRadoTriple 2 x y z) ↔
    (x = 2 ∧ y = 1 ∧ z = 2) ∨ (x = 2 ∧ y = 2 ∧ z = 3) := by
  unfold IsRadoTriple
  omega

theorem avoids_three_iff (χ : ℕ → ℕ) :
    AvoidsMonoSolution 2 3 χ ↔ χ 1 ≠ χ 2 ∧ χ 2 ≠ χ 3 := by
  constructor
  · intro h
    exact ⟨fun he => h ⟨2, 1, 2, by decide, by decide, by decide,
      by unfold IsRadoTriple; decide, he.symm, he⟩,
      fun he => h ⟨2, 2, 3, by decide, by decide, by decide,
        by unfold IsRadoTriple; decide, rfl, he⟩⟩
  · rintro ⟨h₁, h₂⟩ ⟨x, y, z, hx, hy, hz, ht, _, v⟩
    rcases (binary_triples_three x y z).mp ⟨hx, hy, hz, ht⟩ with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h₁ v
    · exact h₂ v

/-- Up to interchanging the two labels, there is just one avoiding prefix. -/
theorem binary_prefix_forced (χ : ℕ → ℕ) (hv : IsValidColoring 3 2 χ)
    (ha : AvoidsMonoSolution 2 3 χ) :
    (χ 1 = 0 ∧ χ 2 = 1 ∧ χ 3 = 0) ∨ (χ 1 = 1 ∧ χ 2 = 0 ∧ χ 3 = 1) := by
  have h₁ := hv 1 (by decide) (by decide)
  have h₂ := hv 2 (by decide) (by decide)
  have h₃ := hv 3 (by decide) (by decide)
  have h := (avoids_three_iff χ).mp ha
  omega

theorem binary_prefix_compression : CompressionHyp 2 2 := by
  intro χ hv ha
  refine ⟨χ 1, hv 1 le_rfl (by decide), ?_⟩
  change OmittedOn 2 1 χ (χ 1)
  intro d hd hd'
  rw [show d = 1 by omega, Nat.mul_one]
  exact ((avoids_three_iff χ).mp ha).1.symm

/-- The only old multiple is 2, so the forced neighbors form the required pair. -/
theorem binary_omitted_pairs : OmittedPairHyp 2 2 := by
  intro χ hv ha c hc miss
  have h₂ : χ 2 ≠ c := miss 1 le_rfl (by decide)
  have forced := binary_prefix_forced χ hv ha
  change PairAt 4 2 χ c
  exact ⟨1, le_rfl, by decide, by omega, by change χ 3 = c; omega⟩

theorem binary_exact_two : IsRadoNumber 2 2 4 :=
  (exact_iff_omitted_pairs le_rfl le_rfl (rado_upper_one 2 le_rfl)
    binary_prefix_compression).mpr binary_omitted_pairs

theorem binary_no_pair_level_one (χ : ℕ → ℕ) (c : ℕ) : ¬ PairAt 2 1 χ c := by
  rintro ⟨j, hj, hn, _, _⟩
  omega

/-- A specified triple, with all three colors and bounds recorded. -/
def MonoTripleAt (b n : ℕ) (χ : ℕ → ℕ) (c x y z : ℕ) : Prop :=
  x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ IsRadoTriple b x y z ∧ χ x = c ∧ χ y = c ∧ χ z = c

theorem MonoTripleAt.solution {b n c x y z : ℕ} {χ : ℕ → ℕ}
    (h : MonoTripleAt b n χ c x y z) : HasMonoSolution b n χ := by
  obtain ⟨hx, hy, hz, ht, u, v, w⟩ := h
  exact ⟨x, y, z, hx, hy, hz, ht, u.trans v.symm, v.trans w.symm⟩

/-- A single prefix witnesses both obstructions and the failure of the blue pair. -/
structure OpeningExample : Prop where
  colors : redBlueRed 1 = 0 ∧ redBlueRed 2 = 1 ∧ redBlueRed 3 = 0
  valid : IsValidColoring 3 2 redBlueRed
  avoids : AvoidsMonoSolution 2 3 redBlueRed
  omitted : ∀ c, c < 2 → (OmittedOn 2 1 redBlueRed c ↔ c = 0)
  redPair : PairAt 4 2 redBlueRed 0
  blueClass : ColorClass 3 redBlueRed 1 = {2}
  noBluePair : ¬ PairAt 4 2 redBlueRed 1
  blueLoop : redBlueRed (4 - 2) = 1
  redBlocked : TopBlock 2 2 redBlueRed 0
  blueBlocked : TopBlock 2 2 redBlueRed 1
  redTriple : MonoTripleAt 2 4 (extendAt 4 0 redBlueRed) 0 4 1 3
  blueTriple : MonoTripleAt 2 4 (extendAt 4 1 redBlueRed) 1 4 2 4

theorem opening_example : OpeningExample where
  colors := ⟨rfl, rfl, rfl⟩
  valid := by
    intro i _ _
    unfold redBlueRed
    split <;> decide
  avoids := (avoids_three_iff _).mpr ⟨by decide, by decide⟩
  omitted := by
    intro c hc
    constructor
    · intro h
      have hn : 1 ≠ c := h 1 le_rfl le_rfl
      omega
    · rintro rfl d hd hd'
      rw [show d = 1 by omega]
      decide
  redPair := ⟨1, le_rfl, le_rfl, rfl, rfl⟩
  blueClass := by
    ext i
    change (1 ≤ i ∧ i ≤ 3 ∧ redBlueRed i = 1) ↔ i = 2
    unfold redBlueRed
    split <;> omega
  noBluePair := by
    rintro ⟨j, hj, hn, u, _⟩
    rw [show j = 1 by omega] at u
    exact (by decide : redBlueRed 1 ≠ 1) u
  blueLoop := rfl
  redBlocked := Or.inl ⟨1, le_rfl, le_rfl, rfl, rfl⟩
  blueBlocked := Or.inr (Or.inr rfl)
  redTriple := by unfold MonoTripleAt IsRadoTriple; decide
  blueTriple := by unfold MonoTripleAt IsRadoTriple; decide

/-- Q₂ holds on every avoiding binary prefix, while the same concrete prefix
violates DPP. Both hypotheses of Theorem 4 hold here. -/
theorem opening_separation :
    OpeningExample ∧ RadoNumberAtMost 2 1 2 ∧ CompressionHyp 2 2 ∧
    OmittedPairHyp 2 2 ∧ ¬ DistancePairProperty 2 2 ∧ IsRadoNumber 2 2 4 := by
  have ex := opening_example
  exact ⟨ex, rado_upper_one 2 le_rfl, binary_prefix_compression, binary_omitted_pairs,
    fun h => ex.noBluePair (h redBlueRed ex.valid ex.avoids 1 (by decide)), binary_exact_two⟩

/-! ## Combined export -/

/-- Named projections retain the distinct domains and hypotheses of P1–P10. -/
structure PaperResults : Prop where
  p1 : ∀ {b D : ℕ}, 2 ≤ b → 1 ≤ D → ∀ χ, AvoidsMonoSolution b (b * D - 1) χ →
    (HasMonoSolution b (b * D) χ ↔ TopBlock b D χ (χ (b * D)))
  p2 : ∀ {b D k : ℕ}, 2 ≤ b → 1 ≤ D → (RadoNumberAtMost b k (b * D) ↔ BlocksAll b k D)
  p3 : ∀ k, 1 ≤ k → ¬ DistancePairProperty 2 k
  p4 : ∀ {b D c : ℕ}, 2 ≤ b → 1 ≤ D → b ∣ D → ∀ χ, OmittedOn b (D - 1) χ c →
    (TopBlock b D χ c ↔ PairAt (b * D) D χ c)
  p5 : ∀ {b k : ℕ}, 2 ≤ b → 2 ≤ k → RadoNumberAtMost b k (b ^ k) → OmittedPairHyp b k
  p6 : ∀ {b k : ℕ}, 2 ≤ b → 2 ≤ k → CompressionHyp b k → OmittedPairHyp b k →
    CascadeCompressionHyp b k
  p7 : ∀ {b k : ℕ}, 2 ≤ b → 2 ≤ k → RadoNumberAtMost b (k - 1) (b ^ (k - 1)) →
    CompressionHyp b k → (IsRadoNumber b k (b ^ k) ↔ OmittedPairHyp b k)
  p8 : ∀ D, 1 ≤ D → ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n ∧ n ≤ 2 * D) → D + 1 ≤ S.card →
    ∃ r, 1 ≤ r ∧ r ≤ D ∧ r ∈ S ∧ r + D ∈ S
  p9 : ∀ b k, 2 ≤ b → 1 ≤ k → DistancePairProperty b k → RadoNumberAtMost b k (b ^ k)
  p10 : ∀ b k, 2 ≤ b → 2 ≤ k → RadoNumberAtMost b (k - 1) (b ^ (k - 1)) →
    (CascadeCompressionHyp b k ↔ RadoNumberAtMost b k (b ^ k))
  extension : ∀ {b D c : ℕ}, 2 ≤ b → 1 ≤ D → ∀ χ χ' : ℕ → ℕ,
    AvoidsMonoSolution b (b * D - 1) χ → (∀ i, 1 ≤ i → i < b * D → χ' i = χ i) →
    χ' (b * D) = c → (HasMonoSolution b (b * D) χ' ↔ TopBlock b D χ c)
  upperOne : ∀ b, 2 ≤ b → RadoNumberAtMost b 1 b
  exactOne : ∀ b, 2 ≤ b → IsRadoNumber b 1 b
  lower : ∀ b k, 2 ≤ b → 1 ≤ k → RadoNumberAtLeast b k (b ^ k)
  valuation : ∀ {b n : ℕ}, 2 ≤ b → 0 < n → ∀ i,
    (bAdicVal b n = i ↔ b ^ i ∣ n ∧ ¬ b ^ (i + 1) ∣ n)
  opening : OpeningExample ∧ RadoNumberAtMost 2 1 2 ∧ CompressionHyp 2 2 ∧
    OmittedPairHyp 2 2 ∧ ¬ DistancePairProperty 2 2 ∧ IsRadoNumber 2 2 4
  openingSolutions : HasMonoSolution 2 4 (extendAt 4 0 redBlueRed) ∧
    HasMonoSolution 2 4 (extendAt 4 1 redBlueRed)
  noPairLevelOne : ∀ χ c, ¬ PairAt 2 1 χ c
  classBound : ∀ {b n D : ℕ}, 2 ≤ b → 1 ≤ D → b * D ≤ n → ∀ χ,
    AvoidsMonoSolution b n χ →
      ((Finset.Icc 1 (2 * D)).filter fun i => χ i = χ (b * D)).card ≤ D
  shortWindow : ∀ {b k : ℕ}, 3 ≤ b → 2 ≤ k → RadoNumberAtMost b (k - 1) (b ^ (k - 1)) →
    ShortWindowTest b k → DistancePairProperty b k
  cascade : ∀ b, 2 ≤ b → ∀ k, 1 ≤ k →
    (∀ j, 2 ≤ j → j ≤ k → CascadeCompressionHyp b j) → RadoNumberAtMost b k (b ^ k)
  firstFailure : ∀ {b k : ℕ}, 2 ≤ b → 1 ≤ k →
    (∀ j, 1 ≤ j → j < k → RadoNumberAtMost b j (b ^ j)) →
    ¬ RadoNumberAtMost b k (b ^ k) → 2 ≤ k ∧ ¬ CascadeCompressionHyp b k

theorem rdl_main : PaperResults where
  p1 := one_point_test
  p2 := upper_iff_blocks
  p3 := binary_dpp_fails
  p4 := omitted_block_iff_pair
  p5 := upper_implies_omitted_pairs
  p6 := keep_omission
  p7 := exact_iff_omitted_pairs
  p8 := dpl_pigeonhole
  p9 := dpl_implies_rado_upper
  p10 := cascade_compression_iff_upper_bound
  extension := one_point_test_extension
  upperOne := rado_upper_one
  exactOne := thm_k1
  lower := thm_lower
  valuation := bAdicVal_eq_iff
  opening := opening_separation
  openingSolutions := ⟨opening_example.redTriple.solution, opening_example.blueTriple.solution⟩
  noPairLevelOne := binary_no_pair_level_one
  classBound := dpl_class_bound
  shortWindow := short_window_implies_dpp
  cascade := thm_cascade_matching
  firstFailure := first_failure

end Proofs.RadoDplLean.RDL_A1
