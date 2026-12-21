import ColdStartV13.VisitGaussianPhysicalSkew
import ColdStartV13.ClockActualJointSkew
namespace ColdStartV13.VisitGaussianJointFrozen
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ClockMatrixInverse
open ColdStartV13.ClockProductRows ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowTensorSums
open ColdStartV13.VisitGaussianInverseSlots ColdStartV13.VisitGaussianPhysicalInverse ColdStartV13.ClockActualJointSkew
open ColdStartV13.ImplicitRowBlockLift
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul from ColdStartV13.GaussianSobolevGrowth
open scoped ContDiff
noncomputable section
variable {ι D:Type} [Fintype ι] [DecidableEq ι] [Fintype D]
local notation "E"=>V ι
local notation "Op"=>E→L[ℝ]E
local notation "J"=>V (Option Bool×ι)

theorem smooth_entries (M:E→Op) (h:Smooth (entries M)):ContDiff ℝ ∞ M:=by
  apply ColdStartV13.GainAxisNativeJacobianSmooth.contDiff_of_columns
  intro j
  let X:=PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)
  have hn:ContDiff ℝ ∞ (fun w:E=>fun i=>entries M i j w):=contDiff_pi.mpr (fun i=>h i j)
  exact X.symm.contDiff.comp hn

private theorem jet_fd (ρ:ℝ) (n:ℕ) (d:Fin n→ι) (f:E→ℝ) (hf:ContDiff ℝ ∞ f) (x:E):
    jet ρ d f x=ρ^n*iteratedFDeriv ℝ n f x (fun l=>basisDir (d l)):=by
  induction n generalizing x with
  | zero=>simp [jet,scaledDerivatives,iteratedFDeriv_zero_apply]
  | succ n ih=>
    unfold jet;rw [List.ofFn_succ]
    change ρ*partialD (d 0) (jet ρ (Fin.tail d) f) x=_
    rw [funext (ih (Fin.tail d))]
    have hF:ContDiff ℝ 1 (iteratedFDeriv ℝ n f):=hf.iteratedFDeriv_right (m:=1) (by simp)
    let v:=fun i:Fin n=>basisDir ((Fin.tail d) i)
    have hv:Differentiable ℝ (fun y=>iteratedFDeriv ℝ n f y v):=
      ((ContinuousMultilinearMap.apply ℝ (fun _:Fin n=>E) ℝ v).contDiff.comp hF).differentiable_one
    rw [ColdStartV13.GaussianSobolevGrowth.partial_const_mul (d 0) x (hv x) (ρ^n)]
    unfold partialD;rw [pow_succ',mul_assoc,(hF.differentiable_one x).iteratedFDeriv_succ_apply_left'];rfl

theorem frozen_raw (ρ:ℝ) (M:E→Op) (h:ContDiff ℝ ∞ M) (n:ℕ) (x:E):
    jetMatrix ρ x (entries M) n=fun z i j=>ρ^n*rawBank M x n z i j:=by
  funext z i j
  change jet ρ z (entries M i j) x=_
  have hs:ContDiff ℝ ∞ (entries M i j):=(EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp (h.clm_apply (contDiff_const (c:=basisDir j)))
  rw [jet_fd ρ n z (entries M i j) hs x]
  exact congrArg (fun t=>ρ^n*t) (rawBank_eq_entry_derivative M x n (h.of_le (by simp)) z i j).symm

omit [DecidableEq ι] in
theorem split_scalar (c:ℝ) {T:(D→ι)→ι→ι→ℝ} {p:ℝ} (h:Split T p):Split (fun d i j=>c*T d i j) (|c| * p):=by
  have H:=allSplits_linearCombination (fun _:PUnit.{1}=>c) (fun _=>p) (fun _=>matrixTensor T) (fun _=>h)
  have he:linearCombination (fun _:PUnit.{1}=>c) (fun _=>matrixTensor T)=matrixTensor (fun d i j=>c*T d i j):=by
    funext z;simp [linearCombination,matrixTensor]
  rw [he] at H;simpa [Split] using H

/-- An unweighted all-split bound can be passed through the already verified
two Gaussian zero-padded skew blocks without inventing a quadratic price.
Only the unweighted output is used; auxiliary test norms are computed explicitly. -/
theorem joint_raw (M:E→Op) (z:J) (n:ℕ) (hM:ContDiff ℝ n M) {p:ℝ} (hp:0≤p)
    (h:Split (rawBank M (projectBlock (some false) z) n) p):
    ContDiff ℝ n (jointSkew M) ∧ Split (rawBank (jointSkew M) z n) (p+p):=by
  let T:=matrixTensor (rawBank M (projectBlock (some false) z) n)
  let K:=fun v:ι→ℝ=>∑ s:Slots (Fin n),|hsNorm (testAt T s v)|
  have hK (v:ι→ℝ):0≤K v:=sum_nonneg (fun _ _=>abs_nonneg _)
  have he:Bound (rawBank M (projectBlock (some false) z) n) (fun v=>Real.sqrt ((K v)^2)) p 1:=by
    refine ⟨h,fun s v=>?_⟩
    change hsNorm (testAt T s v)≤1*Real.sqrt ((K v)^2)
    rw [one_mul,Real.sqrt_sq (hK v)]
    exact (le_abs_self _).trans (single_le_sum (fun i _=>abs_nonneg (hsNorm (testAt T i v))) (mem_univ s))
  have hh:=jointSkew_raw_bound M z n hM (fun v=>(K v)^2) (fun _=>sq_nonneg _) hp zero_le_one he
  exact ⟨hh.1,hh.2.1⟩

set_option maxHeartbeats 800000 in
theorem joint_frozen {ρ p:ℝ} (hρ:0<ρ) (hp:0≤p) (M:E→Op) (z:J) (n:ℕ) (hM:Smooth (entries M))
    (h:Split (jetMatrix ρ (projectBlock (some false) z) (entries M) n) p):
    ContDiff ℝ ∞ (jointSkew M) ∧ Split (jetMatrix ρ z (entries (jointSkew M)) n) (p+p):=by
  have sm:=smooth_entries M hM
  let π:J→L[ℝ]E:=projectBlock (some false)
  have a₁:ContDiff ℝ ∞ (jointPiece M (some false) (some true)):=(blockCLM (I:=ι) (some false) (some true)).contDiff.comp (sm.comp π.contDiff)
  have a₂:ContDiff ℝ ∞ (jointPiece (realAdj ∘ M) (some true) (some false)):=(blockCLM (I:=ι) (some true) (some false)).contDiff.comp ((realAdj.contDiff.comp sm).comp π.contDiff)
  have sm':ContDiff ℝ ∞ (jointSkew M):=a₁.sub a₂
  let t:=ρ^n
  have ht:0<t:=pow_pos hρ _
  rw [frozen_raw ρ M sm n (projectBlock (some false) z)] at h
  have H:=split_scalar (ι:=ι) (D:=Fin n) t⁻¹ h
  have HH:Split (rawBank M (projectBlock (some false) z) n) (t⁻¹*p):=by
    simpa only [←mul_assoc,show t⁻¹*ρ^n=1 from inv_mul_cancel₀ ht.ne',one_mul,abs_of_pos (inv_pos.mpr ht)] using H
  have hv:=joint_raw (ι:=ι) M z n (sm.of_le (by simp)) (mul_nonneg (inv_nonneg.mpr ht.le) hp) HH
  have hh:=split_scalar (ι:=Option Bool×ι) (D:=Fin n) t hv.2
  rw [frozen_raw (ι:=Option Bool×ι) ρ (jointSkew M) sm' n z]
  refine ⟨sm',?_⟩
  have hf:|t| * (t⁻¹*p+t⁻¹*p)=p+p:=by rw [abs_of_pos ht];field_simp
  exact hf ▸ hh

end
end ColdStartV13.VisitGaussianJointFrozen
#print axioms ColdStartV13.VisitGaussianJointFrozen.joint_frozen
