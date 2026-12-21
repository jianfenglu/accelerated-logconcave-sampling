import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The stationary side density changes the observed log ratio, but its contribution
to the momentum column vanishes pointwise. The density in the Gaussian factor and
its normalization are explicit. -/
namespace ColdStartV13.V0903GaussianColumn
open Real ContinuousLinearMap
noncomputable section
variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual (F : S×E→ℝ) (q J : S→ℝ) {c : ℝ} (hc : 0<c)
    (hq : ContDiff ℝ 2 q) (hq₀ : ∀s,0<q s) (hJ : ContDiff ℝ 2 J) :
    let R := fun z : S×E=>log (F z)-log (q z.1*(c*exp (-‖z.2‖^2/2)))
    let K := fun z : S×E=>log (F z)+J z.1+‖z.2‖^2/2
    ContDiff ℝ 2 K → ContDiff ℝ 2 R ∧ ∀z,
      (fderiv ℝ R z).comp (inr ℝ S E)=(fderiv ℝ K z).comp (inr ℝ S E) := by
  intro R K hK
  let V := fun s=> -log (q s)-log c-J s
  have hV : ContDiff ℝ 2 V := ((hq.log (fun s=>(hq₀ s).ne')).neg.sub contDiff_const).sub hJ
  have he : R=K+V ∘ Prod.fst := by
    funext z
    change log (F z)-log (q z.1*(c*exp (-‖z.2‖^2/2)))=(_+_+_)+(-_ -_ -_)
    rw [log_mul (hq₀ _).ne' (mul_pos hc (exp_pos _)).ne',log_mul hc.ne' (exp_pos _).ne',log_exp]
    ring
  rw [he]
  refine ⟨hK.add (hV.comp contDiff_fst),fun z=>?_⟩
  have hd := ((hK.differentiable (by norm_num) z).hasFDerivAt.add
      ((hV.differentiable (by norm_num) z.1).hasFDerivAt.comp z
        (ContinuousLinearMap.fst ℝ S E).hasFDerivAt)).fderiv
  rw [hd]
  ext1 x
  simp

end
end ColdStartV13.V0903GaussianColumn
#print axioms ColdStartV13.V0903GaussianColumn.actual
