module

public import C49a.Defs
import C49a.Asymptotics
import C49a.Block26

/-!
# A lower bound for the Erdős–Szemerédi 3-sunflower-free capacity

`Block26` adds ten sets to G. Du's 26-point block. Applying the chain
estimate to the four new port counts gives the bound below.
-/

@[expose] public section

namespace C49aSunflower

open C49aSunflower.Asymptotics C49aSunflower.Block26

/-- The chain rate bounds the capacity from below, and eventually `f(n) > recordBound ^ n`. -/
theorem c49a_sunflower_lower_bound :
    transferPerronRoot ^ ((24 : ℝ)⁻¹) ≤ sunflowerCapacity ∧
    recordBound < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) :=
  targetStatement_of_block26 block26 card_block26Dom
    block26_port_00 block26_port_01 block26_port_10 block26_port_11

/-- Corollary: exact radical lower bound `ρ(M)^(1/24) ≤ C_49`. -/
theorem transferPerronRoot_le_sunflowerCapacity :
    transferPerronRoot ^ ((24 : ℝ)⁻¹) ≤ sunflowerCapacity :=
  c49a_sunflower_lower_bound.1

/-- Explicit comparison with the previous bound, without transfer-matrix notation. -/
theorem augmented_rate_bounds :
    (1570428740017865 : ℝ) / 10 ^ 15 < recordBound ∧
    recordBound < (26421 + Real.sqrt 586510340) ^ ((24 : ℝ)⁻¹) ∧
    (26421 + Real.sqrt 586510340) ^ ((24 : ℝ)⁻¹) ≤ sunflowerCapacity := by
  have root : transferPerronRoot = 26421 + Real.sqrt 586510340 := by
    unfold transferPerronRoot
    rw [show ((26421 : ℝ) - 26421) ^ 2 + 4 * 16010 * 36634 = 2 ^ 2 * 586510340 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  rw [← root]
  exact ⟨by norm_num [recordBound], recordBound_lt_transferPerronRoot_rpow,
    transferPerronRoot_le_sunflowerCapacity⟩

/-- Strict rational bound `1570435863839853 / 10^15 < C_49`. -/
theorem sunflowerCapacity_gt_recordBound :
    recordBound < sunflowerCapacity :=
  c49a_sunflower_lower_bound.2.1

/-- Corollary: for all sufficiently large `n`, `f(n) > (1570435863839853 / 10^15)^n`. -/
theorem eventually_recordBound_pow_lt_maxSunflowerFree :
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) :=
  c49a_sunflower_lower_bound.2.2

end C49aSunflower
