import RootError

namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

variable {f : Fin d → PowerSeries ℂ}

theorem match_limit (hr : quotientRoots E B r)
    (hf : ∀ i, scaledDet C E B X (f i) = 0)
    (hi : Function.Injective (fun i => constantCoeff (f i)))
    (ht : ∀ i, Tendsto (scaled r i) (cobounded ℂ) (𝓝 (constantCoeff (f i))))
    (i : Fin d) (n : ℕ) :
    Tendsto (fun z => z^n * (approxRoot (f i) n z - scaled r i z)) (cobounded ℂ) (𝓝 0) := by
  let s := univ.erase i
  let v := ∏ j ∈ s, (constantCoeff (f i) - constantCoeff (f j))
  have hv : v ≠ 0 := prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hi.ne (Ne.symm (mem_erase.mp hj).1))
  have hp : Tendsto (fun z => ∏ j ∈ s, (approxRoot (f i) n z - scaled r j z))
      (cobounded ℂ) (𝓝 v) :=
    tendsto_finsetProd s fun j _ => (approx_limit (f i) n).sub (ht j)
  have hl := (residual_limit hr (hf i) n).div hp hv
  rw [zero_div] at hl
  apply hl.congr'
  filter_upwards [hp.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hv)]
    with z hz
  simp only [Pi.div_apply, id_eq,s] at hz ⊢
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_assoc, mul_div_cancel_right₀ _ hz]

#print axioms match_limit
end
end RefinedBMVShift
