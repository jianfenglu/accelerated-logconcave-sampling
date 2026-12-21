import ColdStartV13.RegSpaceOperatorNorm
import ColdStartV13.V13SignedAngularWick
open MeasureTheory ProbabilityTheory Finset InnerProductSpace
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowStars
open ColdStartV13.V13PosteriorForce ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceForceCaps
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq from ColdStartV13.ImplicitRowTensorSlots
namespace ColdStartV13.SignedAngularWickPullback
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι

set_option maxHeartbeats 1000000 in
/-- Output-vs-two-input split, tested by the specified vector. -/
private theorem tested_split (C : E [×2]→L[ℝ]E) {c : ℝ} (hc : 0≤c)
    (h : allSplits (coeffTensor C) c) (e : E) :
    (∑ i:ι,∑ j:ι,(inner ℝ e (C ![basisDir i,basisDir j]))^2)≤c^2*‖e‖^2 := by
  let M := fun (z : Fin 2→ι) (k : ι)=>C (fun j=>basisDir (z j)) k
  have hMat : splitBound M c := by
    have h' := allSplits_rename (Equiv.sumComm PUnit.{1} (Fin 2)) h
    have hE := edgeOp_bound h'
    exact (ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq _ inferInstance _ inferInstance _ _).mp hE
  have hh := energyBound_of_splitBound hc hMat (fun i=>e i)
  have he : energy (fun i=>e i)=‖e‖^2 := (EuclideanSpace.real_norm_sq_eq e).symm
  rw [he] at hh
  have hM (z : Fin 2→ι) : action M (fun i=>e i) z=inner ℝ e (C (fun j=> basisDir (z j))) := by
    simp [action,M,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  rw [energy] at hh
  simp only [hM] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [← Fintype.sum_prod_type (fun p : ι×ι => (inner ℝ e (C ![basisDir p.1,basisDir p.2]))^2)]
  apply Fintype.sum_equiv (finTwoArrowEquiv ι).symm
  intro p
  congr 2
  apply congrArg C
  funext j
  fin_cases j <;> rfl

private theorem row_norm (U : E→L[ℝ]ℝ) : (∑ j,(U (basisDir j))^2)=‖U‖^2 := by
  let e := (toDual ℝ E).symm U
  have he (z : E) : inner ℝ e z = U z := toDual_symm_apply
  have hn : ‖e‖=‖U‖ := (toDual ℝ E).symm.norm_map U
  rw [← hn,EuclideanSpace.real_norm_sq_eq]
  apply sum_congr rfl
  intro j _
  rw [← he,basisDir,EuclideanSpace.inner_single_right]
  simp

def frob (B : E→L[ℝ]E→L[ℝ]ℝ) := ∑ i,∑ j,(B (basisDir i) (basisDir j))^2

private theorem pull_one (B : E→L[ℝ]E→L[ℝ]ℝ) (A : E→L[ℝ]E) :
    (∑ i,∑ j,(B (basisDir i) (A (basisDir j)))^2)≤‖A‖^2*frob B := by
  rw [frob,mul_sum]
  apply sum_le_sum
  intro i _
  let U := B (basisDir i)
  change (∑ j,((U.comp A) (basisDir j))^2)≤‖A‖^2*(∑ j,(U (basisDir j))^2)
  rw [row_norm,row_norm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (U.opNorm_comp_le A) 2).trans_eq (by ring)

/-- Both input contractions cost only the operator norm of the same vertical
resolvent, with no dimension loss. -/
theorem pull_frob (B : E→L[ℝ]E→L[ℝ]ℝ) (A : E→L[ℝ]E) :
    frob (B.bilinearComp A A) ≤ ‖A‖^4*frob B := by
  have h1 := pull_one (B.comp A) A
  have h2 := pull_one B.flip A
  have tr : frob (B.comp A) ≤ ‖A‖^2 * frob B := by
    rw [frob,sum_comm]
    change (∑ i,∑ j,(B (A (basisDir j)) (basisDir i))^2)≤‖A‖^2*frob B
    have hflip : frob B.flip=frob B := by unfold frob; exact sum_comm
    rw [← hflip]
    exact h2
  exact h1.trans ((mul_le_mul_of_nonneg_left tr (sq_nonneg _)).trans_eq (by ring))

/-- The normalized manuscript split estimate gives the unnormalized
dimension-free HS bound for the actual tested quadratic force tensor. -/
theorem tested_hessian_frob (F : E→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    {s : ℝ} (hs : 0<s) (y e : E) :
    let D := fderiv ℝ (fderiv ℝ (posteriorForce F s)) y
    let B := ((ContinuousLinearMap.compL ℝ E E ℝ) (innerSL ℝ e)).comp D
    frob B ≤ (8*(a:ℝ)/s)^2 * ‖e‖^2 := by
  intro D B
  have h := tested_split (jet (posteriorForce F s) y 2)
    (c:=(a:ℝ)*2^2*s/s^2) (by positivity) (posteriorForce_allSplits F ha hF hcv hL hZ hs y 2) e
  have he (i j:ι) : inner ℝ e (jet (posteriorForce F s) y 2 ![basisDir i,basisDir j]) =
      (1/2:ℝ)*B (basisDir i) (basisDir j) := by
    simp [jet,Nat.factorial,iteratedFDeriv_two_apply,B,D,real_inner_smul_right]
  simp_rw [he,mul_pow,← mul_sum] at h
  change frob B ≤ _
  have hh : (1/2:ℝ)^2 * frob B ≤ ((a:ℝ)*2^2*s/s^2)^2 * ‖e‖^2 := h
  have hc : (a:ℝ)*2^2*s/s^2 = (8*(a:ℝ)/s)/2 := by field_simp; ring
  rw [hc] at hh
  linarith

/-- Exact Gaussian Wick contraction bounded in terms of the Frobenius
energy, before either input slot is pulled back. -/
theorem wick_hs (B : E→L[ℝ]E→L[ℝ]ℝ) :
    (∫ g:E,(B g g-∑ i,B (basisDir i) (basisDir i))^2 ∂stdGaussian E)≤2*frob B := by
  let b := fun i j:ι=>B (basisDir i) (basisDir j)
  have h := sum_le_sum (s:=(univ:Finset ι)) (fun i _=>
    sum_le_sum (s:=(univ:Finset ι)) (fun j _=>
      show 2*(b i j*b j i)≤(b i j)^2+(b j i)^2 by nlinarith [sq_nonneg (b i j-b j i)]))
  simp only [sum_add_distrib,←mul_sum] at h
  rw [show (∑ i,∑ j,(b j i)^2)=(∑ i,∑ j,(b i j)^2) from sum_comm] at h
  rw [SignedAngularWick.centered_quadratic_energy]
  change (∑ i,∑ j,(b i j)^2)+(∑ i,∑ j,b i j*b j i)≤2*(∑ i,∑ j,(b i j)^2)
  linarith

def tested (D : E→L[ℝ]E→L[ℝ]E) (e:E) : E→L[ℝ]E→L[ℝ]ℝ :=
  ((ContinuousLinearMap.compL ℝ E E ℝ) (innerSL ℝ e)).comp D

private theorem trace_bound (B : E→L[ℝ]E→L[ℝ]ℝ) :
    (∑ i,B (basisDir i) (basisDir i))^2 ≤ (Fintype.card ι:ℝ)*frob B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset ι)
    (fun _=>1:ι→ℝ) (fun i=>B (basisDir i) (basisDir i))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _=>?_)) (by positivity))
  exact single_le_sum (f:=fun j=>(B (basisDir i) (basisDir j))^2)
    (fun _ _=>sq_nonneg _) (mem_univ i)

/-- The trace vector costs a single dimension by duality, rather than
summing scalar (already dimension-dependent) trace estimates. -/
theorem vector_trace_bound (D : E→L[ℝ]E→L[ℝ]E) {c:ℝ}
    (h : ∀ e, frob (tested D e) ≤ c^2*‖e‖^2) :
    ‖∑ i,D (basisDir i) (basisDir i)‖^2 ≤ (Fintype.card ι:ℝ)*c^2 := by
  let v := ∑ i,D (basisDir i) (basisDir i)
  have ht : (∑ i,tested D v (basisDir i) (basisDir i)) = ‖v‖^2 := by
    change (∑ i,inner ℝ v (D (basisDir i) (basisDir i))) = ‖v‖^2
    rw [←inner_sum]
    exact real_inner_self_eq_norm_sq _
  have hh := (trace_bound (tested D v)).trans (mul_le_mul_of_nonneg_left (h v) (by positivity))
  rw [ht] at hh
  change ‖v‖^2≤_
  by_cases hv : v=0
  · rw [hv,norm_zero,zero_pow (by decide)]; positivity
  · have hp : 0<‖v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [hh]


omit [DecidableEq ι] in
private theorem quadratic_memLp (B : E→L[ℝ]E→L[ℝ]ℝ) :
    MemLp (fun x=>B x x) 2 (stdGaussian E) := by
  have hg : GaussianSobolevGrowth.PolyGrowth (fun x=>B x x) := by
    refine ⟨‖B‖,norm_nonneg B,1,fun z=>?_⟩
    have h := ((B z).le_opNorm z).trans (mul_le_mul_of_nonneg_right (B.le_opNorm z) (norm_nonneg z))
    rw [Real.norm_eq_abs] at h
    rw [pow_one]
    nlinarith [norm_nonneg B]
  rw [← gaussian_eq_stdGaussian]
  exact hg.memLp_two (by fun_prop)

private theorem uncentered (B : E→L[ℝ]E→L[ℝ]ℝ) :
    (∫ g:E,(B g g)^2 ∂stdGaussian E) ≤ 2*frob B + (∑ i,B (basisDir i) (basisDir i))^2 := by
  let f := fun x:E=>B x x
  let p := stdGaussian E
  have hF : MemLp f 2 p := quadratic_memLp B
  have hvar := variance_eq_sub hF
  rw [variance_eq_integral hF.aestronglyMeasurable.aemeasurable] at hvar
  change (∫ x:E, (B x x-(∫ z:E,B z z ∂stdGaussian E))^2 ∂stdGaussian E) =
    (∫ x:E,(B x x)^2 ∂stdGaussian E) - (∫ x:E,B x x ∂stdGaussian E)^2 at hvar
  rw [SignedAngularWick.quadratic_mean] at hvar
  linarith only [hvar,wick_hs B]

/-- Full, uncentered second moment of the vector quadratic.  Both the
centered fluctuations and the one vector trace have now been priced. -/
theorem vector_quadratic_moment (D : E→L[ℝ]E→L[ℝ]E) {c:ℝ}
    (h : ∀ e, frob (tested D e) ≤ c^2*‖e‖^2) :
    (∫ g:E,‖D g g‖^2 ∂stdGaussian E)≤3*(Fintype.card ι:ℝ)*c^2 := by
  let B := fun i:ι=>tested D (basisDir i)
  let v := ∑ i,D (basisDir i) (basisDir i)
  have hB (i:ι) (x y:E) : B i x y=D x y i := by
    change inner ℝ (basisDir i) (D x y)=_
    simp [basisDir,EuclideanSpace.inner_single_left]
  have hI (i:ι) : Integrable (fun x:E => (B i x x)^2) (stdGaussian E) :=
    (quadratic_memLp (B i)).integrable_sq
  have hf (x:E) : ‖D x x‖^2=∑ i,(B i x x)^2 := by
    simp only [hB,EuclideanSpace.real_norm_sq_eq]
  have ht (i:ι) : ∑ j,B i (basisDir j) (basisDir j)=v i := by
    simp only [hB,v]
    exact (map_sum (PiLp.proj (𝕜:=ℝ) 2 (fun _:ι=>ℝ) i) _ _).symm
  have hV := vector_trace_bound D h
  have hrow (i:ι) : frob (B i)≤c^2 := by
    simpa [B,basisDir,EuclideanSpace.single] using h (basisDir i)
  simp_rw [hf]
  rw [integral_finsetSum univ (fun i _=>hI i)]
  calc
    _ ≤ ∑ i,(2*c^2+(v i)^2) := by
      apply sum_le_sum
      intro i _
      have hh := uncentered (B i)
      rw [ht] at hh
      linarith only [hh,hrow i]
    _ = (Fintype.card ι:ℝ)*(2*c^2)+‖v‖^2 := by
      rw [sum_add_distrib,EuclideanSpace.real_norm_sq_eq]; simp
    _ ≤ _ := by dsimp [v] at *; linarith only [hV]


/-- Dimension-sharp, *uncentered* Gaussian moment of the actual posterior
spatial second derivative hit twice by a single linear Gaussian response. -/
theorem posterior_second_gaussian (F : E→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    {s : ℝ} (hs : 0<s) (y : E) (A : E→L[ℝ]E) :
    let D := fderiv ℝ (fderiv ℝ (posteriorForce F s)) y
    (∫ g:E,‖D (A g) (A g)‖^2 ∂stdGaussian E) ≤
      3*(Fintype.card ι:ℝ)*((8*(a:ℝ)/s)*‖A‖^2)^2 := by
  intro D
  apply vector_quadratic_moment (D.bilinearComp A A)
  intro e
  change frob ((tested D e).bilinearComp A A) ≤ _
  calc
    _ ≤ ‖A‖^4*frob (tested D e) := pull_frob _ A
    _ ≤ ‖A‖^4*((8*(a:ℝ)/s)^2 * ‖e‖^2) :=
      mul_le_mul_of_nonneg_left (tested_hessian_frob F ha hF hcv hL hZ hs y e) (by positivity)
    _ = _ := by ring


theorem vector_quadratic_integrable (D : E→L[ℝ]E→L[ℝ]E) :
    Integrable (fun g:E=>‖D g g‖^2) (stdGaussian E) := by
  let B := fun i:ι=>tested D (basisDir i)
  have he (i:ι) (g:E) : B i g g=D g g i := by
    change inner ℝ (basisDir i) (D g g)=_
    simp [basisDir,EuclideanSpace.inner_single_left]
  have hI (i:ι) : Integrable (fun g:E=>(B i g g)^2) (stdGaussian E) :=
    (quadratic_memLp (B i)).integrable_sq
  exact (integrable_finsetSum univ (fun i _=>hI i)).congr (ae_of_all _ (fun g=>by
    simp only [he,EuclideanSpace.real_norm_sq_eq]))

end
end ColdStartV13.SignedAngularWickPullback
#print axioms ColdStartV13.SignedAngularWickPullback.pull_frob
#print axioms ColdStartV13.SignedAngularWickPullback.tested_hessian_frob
#print axioms ColdStartV13.SignedAngularWickPullback.vector_trace_bound
#print axioms ColdStartV13.SignedAngularWickPullback.vector_quadratic_moment
#print axioms ColdStartV13.SignedAngularWickPullback.posterior_second_gaussian

