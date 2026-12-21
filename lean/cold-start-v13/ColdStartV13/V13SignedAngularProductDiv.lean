import ColdStartV13.GainAngularAdjoint
import ColdStartV13.GaussianSobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.GainAngularAdjoint
namespace ColdStartV13.SignedAngularProductDiv
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "W" => E × E

def γ₂ (ι:Type) [Fintype ι] : Measure (V ι × V ι) :=
  (stdGaussian (V ι)).prod (stdGaussian (V ι))

def ei (j:Bool×ι) : W := if j.1 then (0,basisDir j.2) else (basisDir j.2,0)
def coord (j:Bool×ι) (p:W) : ℝ := if j.1 then p.2 j.2 else p.1 j.2

omit [DecidableEq ι] in
theorem coord_contDiff {n:WithTop ℕ∞} (j:Bool×ι):ContDiff ℝ n (coord j) := by
  rcases j with ⟨b,i⟩
  cases b
  · exact (EuclideanSpace.proj i : E→L[ℝ]ℝ).contDiff.comp contDiff_fst
  · exact (EuclideanSpace.proj i : E→L[ℝ]ℝ).contDiff.comp contDiff_snd

theorem expand (p:W) : ∑ j:Bool×ι, coord j p • ei j=p := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  apply Prod.ext <;> apply PiLp.ext <;> intro i
  · simp [coord,ei,basisDir,Prod.fst_sum,Pi.single_apply]
  · simp [coord,ei,basisDir,Prod.snd_sum,Pi.single_apply]

theorem pair_stein (j:Bool×ι) (φ:W→ℝ) (hφ:ContDiff ℝ 1 φ) (hφs:HasCompactSupport φ) :
    (∫ p,φ p * coord j p ∂γ₂ ι)=∫ p,fderiv ℝ φ p (ei j) ∂γ₂ ι := by
  rcases j with ⟨b,i⟩
  have hR (f:W→ℝ) (hc:ContDiff ℝ 1 f) (hs:HasCompactSupport f):
      (∫ p,f p * p.2 i ∂γ₂ ι)=∫ p,fderiv ℝ f p (0,basisDir i) ∂γ₂ ι := by
    have h:=independent_row_adjoint (fun _:E=>ContinuousLinearMap.id ℝ E) continuous_const f hc hs (basisDir i)
    simpa only [γ₂,basisDir,ContinuousLinearMap.id_apply,ContinuousLinearMap.adjoint_id,
      EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul] using h
  cases b
  · let π:=ContinuousLinearEquiv.prodComm ℝ E E
    let f:=φ ∘ π
    have hc:ContDiff ℝ 1 f:=hφ.comp π.toContinuousLinearMap.contDiff
    have hs:HasCompactSupport f:=HasCompactSupport.intro (hφs.image π.symm.continuous) (by
      intro p hp
      change φ (π p)=0
      apply image_eq_zero_of_notMem_tsupport
      exact fun hh=>hp ⟨π p,hh,π.symm_apply_apply p⟩)
    have h:=hR f hc hs
    let A:=fun p:W=>φ p * p.1 i
    let B:=fun p:W=>fderiv ℝ φ p (basisDir i,0)
    have hA:(fun p:W=>f p*p.2 i)=fun p=>A p.swap:=rfl
    have hB:(fun p:W=>fderiv ℝ f p (0,basisDir i))=fun p=>B p.swap:=by
      funext p
      rw [(hφ.differentiable one_ne_zero (π p)).hasFDerivAt.comp p π.toContinuousLinearMap.hasFDerivAt |>.fderiv]
      rfl
    rw [hA,hB] at h
    unfold γ₂ at h
    rw [integral_prod_swap,integral_prod_swap] at h
    exact h
  · exact hR φ hφ hφs

/-- Actual two-seed Gaussian divergence, using both and only both
noise blocks. Spatial derivatives are taken on the original pair. -/
def div (U:W→W) (p:W) : ℝ :=
  ∑ j:Bool×ι, (coord j p*coord j (U p) - fderiv ℝ (coord j ∘ U) p (ei j))

theorem div_cont (U:W→W) (hU:ContDiff ℝ 1 U):Continuous (div U) := by
  apply continuous_finsetSum
  intro j _
  exact ((coord_contDiff (n:=1) j).continuous.mul ((coord_contDiff (n:=1) j).comp hU).continuous).sub
    ((contDiff_one_iff_fderiv.mp ((coord_contDiff (n:=1) j).comp hU)).2.clm_apply continuous_const)

theorem adj_pair (U:W→W) (hU:ContDiff ℝ 1 U) (φ:W→ℝ)
    (hφ:ContDiff ℝ 1 φ) (hφs:HasCompactSupport φ) :
    (∫p,φ p*div U p ∂γ₂ ι)=∫p,fderiv ℝ φ p (U p) ∂γ₂ ι:=by
  let Γ:=γ₂ ι
  let : IsFiniteMeasure Γ:=inferInstanceAs (IsFiniteMeasure ((stdGaussian E).prod (stdGaussian E)))
  let a:=fun (j:Bool×ι)(p:W)=>coord j p*coord j (U p)-fderiv ℝ (coord j ∘ U) p (ei j)
  let d:=fun (j:Bool×ι)(p:W)=>fderiv ℝ φ p (coord j (U p) • ei j)
  have hUC(j:Bool×ι):ContDiff ℝ 1 (coord j ∘ U):=(coord_contDiff j).comp hU
  have hcD : Continuous (fderiv ℝ φ):=(contDiff_one_iff_fderiv.mp hφ).2
  have hAi(j:Bool×ι):Integrable (fun p=>φ p*a j p) Γ:=
    (hφ.continuous.mul (((coord_contDiff (n:=1) j).continuous.mul (hUC j).continuous).sub
      (((contDiff_one_iff_fderiv.mp (hUC j)).2).clm_apply continuous_const))).integrable_of_hasCompactSupport hφs.mul_right
  have hDi(j:Bool×ι):Integrable (d j) Γ:=by
    have hc:Continuous (d j):=hcD.clm_apply ((hUC j).continuous.smul continuous_const)
    apply hc.integrable_of_hasCompactSupport
    exact HasCompactSupport.intro (hφs.fderiv ℝ) (fun p hp=>by simp [d,image_eq_zero_of_notMem_tsupport hp])
  have hOne(j:Bool×ι):(∫p,φ p*a j p ∂Γ)=∫p,d j p ∂Γ:=by
    have hS:=pair_stein j (φ*(coord j ∘ U)) (hφ.mul (hUC j)) hφs.mul_right
    let L:=fun p:W=>φ p*(coord j (U p)*coord j p)
    let V:=fun p:W=>φ p*(fderiv ℝ (coord j ∘ U) p (ei j))
    have hL:Integrable L Γ:=(hφ.continuous.mul ((hUC j).continuous.mul (coord_contDiff (n:=1) j).continuous)).integrable_of_hasCompactSupport hφs.mul_right
    have hV:Integrable V Γ:=(hφ.continuous.mul (((contDiff_one_iff_fderiv.mp (hUC j)).2).clm_apply continuous_const)).integrable_of_hasCompactSupport hφs.mul_right
    have h1:(fun p:W=>(φ * (coord j ∘ U)) p * coord j p)=L:=by funext p;dsimp [L];ring
    have h2:(fun p:W=>fderiv ℝ (φ * (coord j ∘ U)) p (ei j))=fun p=>V p+d j p:=by
      funext p
      rw [((hφ.differentiable one_ne_zero p).hasFDerivAt.mul ((hUC j).differentiable one_ne_zero p).hasFDerivAt).fderiv]
      simp only [V,d,Function.comp_apply,add_apply,smul_apply,smul_eq_mul,map_smul]
    have h3:(fun p=>φ p*a j p)=fun p=>L p-V p:=by funext p;dsimp [a,L,V];ring
    change (∫p,_ ∂Γ)=∫p,_ ∂Γ at hS
    rw [h1,h2,integral_add hV (hDi j)] at hS
    rw [h3,integral_sub hL hV,hS];ring
  have hE(p:W):fderiv ℝ φ p (U p)=∑j:Bool×ι,d j p:=by
    rw [← map_sum]; exact congrArg (fderiv ℝ φ p) (expand (U p)).symm
  simp only [div,mul_sum,hE]
  rw [integral_finsetSum _ (fun j _=>hAi j),integral_finsetSum _ (fun j _=>hDi j)]
  exact sum_congr rfl fun j _=>hOne j

/-- Weak and strong original Gaussian divergences agree almost
everywhere without any growth assumption on the coefficient. -/
theorem ae_eq_div (f:W→ℝ) (U:W→W) (hf:Continuous f) (hU:ContDiff ℝ 1 U)
    (h:∀φ:W→ℝ,ContDiff ℝ 1 φ→HasCompactSupport φ→
      (∫p,φ p*f p ∂γ₂ ι)=∫p,fderiv ℝ φ p (U p) ∂γ₂ ι):
    f=ᵐ[γ₂ ι] div U := by
  let : IsFiniteMeasure (γ₂ ι):=inferInstanceAs (IsFiniteMeasure ((stdGaussian E).prod (stdGaussian E)))
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable (div_cont U hU).locallyIntegrable
  intro φ hc hs
  exact (h φ (hc.of_le (by norm_num)) hs).trans (adj_pair U hU φ (hc.of_le (by norm_num)) hs).symm

end
end ColdStartV13.SignedAngularProductDiv
#print axioms ColdStartV13.SignedAngularProductDiv.ae_eq_div

