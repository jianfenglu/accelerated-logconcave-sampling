import ColdStartV13.V13SignedAngularScheduleScale
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularScheduleScale ColdStartV13.SignedAngularChart
open ColdStartV13.ImplicitRowVolterra
namespace ColdStartV13.SignedAngularSlopeJet
noncomputable section

def firstSlope (ψ:ℝ) (j:Bool) (s:ℝ):ℝ:=by
  classical
  exact if j=true ∧ s∈leg true then -2*ψ else 0

theorem signed_slope_deriv (t ψ z s:ℝ) (j:Bool):
    HasDerivAt (fun q=>V13OrderedGainGeometry.slope t (signedAngle ψ q) j s) (firstSlope ψ j s) z:=by
  have hz:= (hasDerivAt_const z (1/2:ℝ)).sub (hasDerivAt_id z)
  have hθ:HasDerivAt (signedAngle ψ) (-ψ) z:=by
    change HasDerivAt (fun u : ℝ=>ψ*(1/2-u)) (-ψ) z
    simpa only [Pi.sub_apply,id_eq,zero_sub,mul_neg,mul_one] using hz.const_mul ψ
  cases j
  · by_cases hs:s∈leg false
    · simpa [V13OrderedGainGeometry.slope,firstSlope,hs] using (hasDerivAt_const z (2*t))
    · simpa [V13OrderedGainGeometry.slope,firstSlope,hs] using (hasDerivAt_const z (0:ℝ))
  · by_cases hs:s∈leg true
    · simpa [V13OrderedGainGeometry.slope,firstSlope,hs,mul_neg,neg_mul] using hθ.const_mul 2
    · simpa [V13OrderedGainGeometry.slope,firstSlope,hs] using (hasDerivAt_const z (0:ℝ))

/-- When varying only the actual signed angle, the physical time
V13OrderedGainGeometry.slope is affine. There is no differentiated moving cutoff. -/
theorem signed_slope_tail (t ψ z s:ℝ) (j:Bool) (n:ℕ) (hn:2≤n):
    iteratedDeriv n (fun q=>V13OrderedGainGeometry.slope t (signedAngle ψ q) j s) z=0:=by
  obtain ⟨k,rfl⟩:∃k,n=k+1:=⟨n-1,by omega⟩
  rw [iteratedDeriv_succ',show deriv (fun q=>V13OrderedGainGeometry.slope t (signedAngle ψ q) j s)
    =(fun _=>firstSlope ψ j s) from funext fun q=>(signed_slope_deriv t ψ q s j).deriv,iteratedDeriv_const]
  simp [show k≠0 by omega]

theorem signed_slope_budget {t ψ z:ℝ} (hd:t^2+(signedAngle ψ z)^2<1) (hψ:|ψ|≤1) (s:ℝ) (j:Bool) (k:ℕ):
    |iteratedDeriv k (fun q=>V13OrderedGainGeometry.slope t (signedAngle ψ q) j s) z|≤2:=by
  have ht:|t|≤1:=abs_le.mpr ⟨by nlinarith [sq_nonneg (signedAngle ψ z)],by nlinarith [sq_nonneg (signedAngle ψ z)]⟩
  have hθ:|signedAngle ψ z|≤1:=abs_le.mpr ⟨by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t]⟩
  cases k with
  | zero=>
    rw [iteratedDeriv_zero]
    by_cases hs:s∈leg j
    · cases j <;> simp only [V13OrderedGainGeometry.slope,Set.indicator_of_mem hs,Bool.false_eq_true,ite_false,ite_true,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] <;> linarith
    · simp [V13OrderedGainGeometry.slope,Set.indicator_of_notMem hs]
  | succ k=>
    cases k with
    | zero=>
      rw [show 0+1=1 from rfl,iteratedDeriv_one,(signed_slope_deriv t ψ z s j).deriv]
      by_cases h:j=true ∧ s∈leg true
      · simp only [firstSlope,ite_eq_left h,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        linarith
      · simp [firstSlope,h]
    | succ k=>rw [signed_slope_tail t ψ z s j _ (by omega),abs_zero];norm_num
end
end ColdStartV13.SignedAngularSlopeJet
#print axioms ColdStartV13.SignedAngularSlopeJet.signed_slope_tail
#print axioms ColdStartV13.SignedAngularSlopeJet.signed_slope_budget
