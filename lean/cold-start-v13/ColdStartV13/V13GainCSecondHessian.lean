import ColdStartV13.V13GainCSecondPrefix
import ColdStartV13.V13GainCFirstHessian
import ColdStartV13.V13GainCSecondDifferential
import ColdStartV13.GainAxisRemoveAffine

/-!
# Genuine two Gaussian-column derivative cuts for the physical H row

Only the actual center path slots are precomposed. For H=(DA)∘T,
the derivative pair splits into two scaled copies of DT or a single
output-vs-two-directions cut of the true scaled D²T. The untouched
input and output end cuts do not pay a factor of the dimension.
-/
namespace ColdStartV13.V13GainCSecondHessian

open Finset Set MeasureTheory Filter ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowContractions ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowKernelBlocks
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.V13GainCFirstCalculus ColdStartV13.V13GainCFirstTensor
open ColdStartV13.V13GainCFirstSource ColdStartV13.V13GainCFirstHessian
open ColdStartV13.V13GainCRankFourCross ColdStartV13.V13GainCSecondInverseCuts
open ColdStartV13.V13GainCSecondDifferential
open ColdStartV13.GibbsCurvature ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.RegSpaceEuclideanCaps
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open private ColdStartV13.V13GainCFirstSource.outputSplit_of_allTests from ColdStartV13.V13GainCFirstSource
open private ColdStartV13.V13GainCSecondForce.sourceCoeff₂ from ColdStartV13.V13GainCSecondForce
open private ColdStartV13.V13GainCSecondForce.sourceCoeff_third from ColdStartV13.V13GainCSecondForce
open private ColdStartV13.V13GainCSecondForce.twoCuts_of_allTests₂ from ColdStartV13.V13GainCSecondForce
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open scoped ContDiff

noncomputable section
variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]

/-- Contract the complete pair of derivative directions but not
the genuine matrix input or output. -/
private def joinDirections (F : I→I→D→ℝ) (M : D→(I×I)→ℝ) : RankFour I :=
  fun i j k l=>∑ p,F i j p*M p (k,l)

private theorem joinDirections_cuts {F : I→I→D→ℝ} {M : D→(I×I)→ℝ} {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b)
    (ho : splitBound (fun i (q : D×I)=>F i q.2 q.1) a)
    (hi : splitBound (fun i (q : D×I)=>F q.2 i q.1) a) (hM : splitBound M b) :
    twoCuts₂ (joinDirections F M) (a*b) := by
  let K := kron M (delta (I:=I))
  have hK : splitBound K b :=
    by simpa only [mul_one] using splitBound_kron hb zero_le_one hM splitBound_delta
  have he (P : I→I→D→ℝ) : outputSplit₂ (joinDirections P M) =
      mm (fun i (q : D×I)=>P i q.2 q.1) K := by
    funext i q
    unfold outputSplit₂ joinDirections mm K
    rw [Fintype.sum_prod_type]
    symm
    apply sum_congr rfl
    intro p _
    rw [sum_eq_single q.2]
    · simp [kron,delta]
    · intro j _ hj
      simp [kron,delta,hj]
    · simp
  refine ⟨?_,?_⟩
  · rw [he F]
    exact splitBound_mm ha hb ho hK
  · change splitBound (outputSplit₂ (joinDirections (fun i j p=>F j i p) M)) _
    rw [he]
    exact splitBound_mm ha hb hi hK

omit [DecidableEq I] in
private theorem invD₂_apply (F : V I→Endo I) (x v w : V I) :
    inverseD₂ F x v w = (fderiv ℝ (fderiv ℝ F) x v) w := by
  simp only [inverseD₂,iteratedFDeriv_succ_apply_right (n:=1),Fin.init_snoc,
    Fin.snoc_last,iteratedFDeriv_one_apply]

private def d2center (Y : V I→V I) (x v w : V I) : V I :=
  (fderiv ℝ (fderiv ℝ Y) x v) w

omit [DecidableEq I] in
private theorem d2center_iter (Y : V I→V I) (x v w : V I) :
    d2center Y x v w=iteratedFDeriv ℝ 2 Y x (Fin.snoc (fun _ : Fin 1=>v) w) := by
  simp only [d2center,iteratedFDeriv_succ_apply_right (n:=1),Fin.init_snoc,
    Fin.snoc_last,iteratedFDeriv_one_apply]

set_option maxHeartbeats 1100000 in
omit [DecidableEq I] in
private theorem comp_second_scaled (F : V I→Endo I) (Y : V I→V I)
    (hF : ContDiff ℝ ω F) (hY : ContDiff ℝ ω Y) (x v w : V I) (ρ : ℝ) :
    ρ^2 • inverseD₂ (F ∘ Y) x v w =
      inverseD₂ F (Y x) ((ρ • fderiv ℝ Y x) v) ((ρ • fderiv ℝ Y x) w)+
        fderiv ℝ F (Y x) (ρ^2 • d2center Y x v w) := by
  have h1F := hF.fderiv_right (m:=ω) (by simp)
  have h1Y := hY.fderiv_right (m:=ω) (by simp)
  let G := fderiv ℝ F ∘ Y
  let Z := fun z=>fderiv ℝ Y z w
  have hG := (h1F.comp hY).differentiable (by simp)
  have hZ := (h1Y.clm_apply (contDiff_const (c:=w))).differentiable (by simp)
  have he (z : V I) :
      d₁ (F ∘ Y) z w=G z (Z z) := by
    unfold d₁ G Z
    rw [fderiv_comp z (hF.differentiable (by simp) _) (hY.differentiable (by simp) _)]
    rfl
  have hDZ : fderiv ℝ Z x = (ContinuousLinearMap.apply ℝ (V I) w).comp
      (fderiv ℝ (fderiv ℝ Y) x) :=
    ((ContinuousLinearMap.apply ℝ (V I) w).hasFDerivAt.comp x
      (h1Y.differentiable (by simp) x).hasFDerivAt).fderiv
  have he' : (fun z=>d₁ (F ∘ Y) z w)=fun z=>G z (Z z) := funext he
  have h₀ : inverseD₂ (F ∘ Y) x v w =
      fderiv ℝ F (Y x) (d2center Y x v w)+
        inverseD₂ F (Y x) (fderiv ℝ Y x v) (fderiv ℝ Y x w) := by
    rw [show inverseD₂ (F ∘ Y) x v w=d₂ (F ∘ Y) x v w from
      (d₂_eq_iterated _ (hF.comp hY) x v w).symm]
    unfold d₂
    rw [he',fderiv_clm_apply (hG x) (hZ x),hDZ,add_apply,comp_apply,flip_apply]
    rw [show fderiv ℝ G x=(fderiv ℝ (fderiv ℝ F) (Y x)).comp (fderiv ℝ Y x) from
      fderiv_comp x (h1F.differentiable (by simp) _) (hY.differentiable (by simp) _)]
    rw [invD₂_apply]
    rfl
  rw [h₀,smul_add,invD₂_apply,invD₂_apply]
  simp only [smul_apply,map_smul,smul_smul,pow_two]
  exact add_comm _ _

private theorem d2DoubleRead (F : V I→Endo I) (W : Endo I) (x : V I) :
    coeff₂ (fun v w=>inverseD₂ F x (W v) (W w)) =
      joinDirections (fun i j (q : I×I)=>coeff₂ (inverseD₂ F x) i j q.1 q.2)
        (kron (linearMatrix W) (linearMatrix W)) := by
  funext i j k l
  let P := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i).comp
    (ContinuousLinearMap.apply ℝ (V I) (basisDir j))
  let D₀ := fderiv ℝ (fderiv ℝ F) x
  let u := W (basisDir l)
  let v := W (basisDir k)
  have hl : ∀ w, inverseD₂ F x u w=(D₀ u) w := fun w=>invD₂_apply F x u w
  change P (inverseD₂ F x u v)=_
  rw [hl]
  have hv := congrArg (P.comp (D₀ u)) (ColdStartV13.ImplicitRowStarCML.basisDir_sum v)
  simp only [comp_apply,map_sum,map_smul,smul_eq_mul] at hv
  rw [← hv]
  unfold joinDirections
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k' _
  let L := P.comp ((ContinuousLinearMap.apply ℝ (Endo I) (basisDir k')).comp D₀)
  have hu := congrArg L (ColdStartV13.ImplicitRowStarCML.basisDir_sum u)
  simp only [L,comp_apply,ContinuousLinearMap.apply_apply,map_sum,map_smul,smul_eq_mul] at hu
  rw [← hu,mul_sum]
  apply sum_congr rfl
  intro l' _
  simp only [u,v,P,D₀,kron,coeff₂,linearMatrix,invD₂_apply,
    ContinuousLinearMap.apply_apply,comp_apply,PiLp.proj_apply]
  ring

private def secondCenterMatrix (Y : V I→V I) (x : V I) (ρ : ℝ) (p : I) (q : I×I) : ℝ :=
  (ρ^2 • d2center Y x (basisDir q.2) (basisDir q.1)) p

private theorem d2JoinRead (F : V I→Endo I) (Y : V I→V I) (x : V I) (ρ : ℝ) :
    coeff₂ (fun v w=>fderiv ℝ F (Y x) (ρ^2 • d2center Y x v w)) =
    joinDirections (jacobianCoeff (fderiv ℝ F (Y x))) (secondCenterMatrix Y x ρ) := by
  funext i j k l
  let f := ρ^2 • d2center Y x (basisDir l) (basisDir k)
  let P := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i).comp
    ((ContinuousLinearMap.apply ℝ (V I) (basisDir j)).comp (fderiv ℝ F (Y x)))
  have he := congrArg P (ColdStartV13.ImplicitRowStarCML.basisDir_sum f)
  change P f=_
  simpa only [f,P,comp_apply,ContinuousLinearMap.apply_apply,PiLp.proj_apply,
    map_sum,map_smul,smul_eq_mul,joinDirections,jacobianCoeff,secondCenterMatrix,mul_comm] using he.symm

set_option maxHeartbeats 850000 in
private theorem hessian_chain_second_cuts (A Y : V I→V I) (hA : ContDiff ℝ ω A)
    (hY : ContDiff ℝ ω Y) (x : V I) (ρ : ℝ) {a₁ a₂ d₁ d₂ : ℝ}
    (ha₁ : 0≤a₁) (ha₂ : 0≤a₂) (hd₁ : 0≤d₁) (hd₂ : 0≤d₂)
    (h₁ : firstCuts 1 (fderiv ℝ A) (Y x) a₁)
    (h₂ : secondCuts 1 (fderiv ℝ A) (Y x) a₂)
    (hD : ‖ρ • fderiv ℝ Y x‖≤d₁)
    (hDD : splitBound (secondCenterMatrix Y x ρ) d₂) :
    secondCuts ρ (fderiv ℝ A ∘ Y) x (a₂*(d₁*d₁)+a₁*d₂) := by
  let F := fderiv ℝ A
  let W := ρ • fderiv ℝ Y x
  have hF : ContDiff ℝ ω F := hA.fderiv_right (m:=ω) (by simp)
  have hWr : splitBound (linearMatrix W) d₁ := fun u v=>
    (linearMatrix_splitBound W u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
  have ht : twoCuts₂ (coeff₂ (inverseD₂ F (Y x))) a₂ :=
    by simpa only [secondCuts,one_pow,one_smul] using h₂
  have hP : twoCuts₂ (coeff₂ (fun v w=>inverseD₂ F (Y x) (W v) (W w))) (a₂*(d₁*d₁)) := by
    rw [d2DoubleRead]
    exact joinDirections_cuts ha₂ (mul_nonneg hd₁ hd₁) ht.1 ht.2
      (splitBound_kron hd₁ hd₁ hWr hWr)
  have hf : twoCuts (jacobianCoeff (fderiv ℝ F (Y x))) a₁ :=
    by simpa only [firstCuts,one_smul] using h₁
  have hR : twoCuts₂ (coeff₂ (fun v w=>fderiv ℝ F (Y x) (ρ^2 • d2center Y x v w))) (a₁*d₂) := by
    rw [d2JoinRead]
    exact joinDirections_cuts ha₁ hd₂ hf.1 hf.2 hDD
  have he : coeff₂ (fun v w=>ρ^2 • inverseD₂ (F ∘ Y) x v w) =
      fun i j k l=>
        coeff₂ (fun v w=>inverseD₂ F (Y x) (W v) (W w)) i j k l+
        coeff₂ (fun v w=>fderiv ℝ F (Y x) (ρ^2 • d2center Y x v w)) i j k l := by
    funext i j k l
    simp only [coeff₂,comp_second_scaled F Y hF hY,add_apply,PiLp.add_apply,W]
  change twoCuts₂ _ _
  rw [he]
  exact twoCuts₂_add hP hR

private theorem center_split_actual (Y : V I→V I) (x : V I) (ρ : ℝ) {m : ℝ}
    (h : allTests (coeffTensor (ρ^2 • iteratedFDeriv ℝ 2 Y x))
      (fun _ v=>Real.sqrt (energy v)) m) : splitBound (secondCenterMatrix Y x ρ) m := by
  let T : RankThree I := fun i j k=>secondCenterMatrix Y x ρ i (j,k)
  have hE : sourceCoeff T = coeffTensor (ρ^2 • iteratedFDeriv ℝ 2 Y x) := by
    funext q
    unfold sourceCoeff T secondCenterMatrix coeffTensor
    rw [d2center_iter]
    have ht : Fin.snoc (fun _ : Fin 1=>basisDir (q (.inr 0))) (basisDir (q (.inr 1))) =
        (fun k : Fin 2=>basisDir (q (.inr k))) := by
      funext k
      fin_cases k <;> rfl
    rw [ht]
    rfl
  have hO := ColdStartV13.V13GainCFirstSource.outputSplit_of_allTests (hE.symm ▸ h)
  exact splitBound_reindex hO (Equiv.refl I) (Equiv.prodComm I I)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1700000 in
/-- On the physical H row, both actual second Hilbert cuts remain
dimension free. The center hypotheses are exactly the scheduled
first norm/second displacement budget, not a supposed H derivative. -/
theorem physical_H_secondCuts
    {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {r ρ w : ℝ}
    (hk : 1≤κ) (ha : 0<a) (ha₁ : (a:ℝ)≤1/128)
    (hr : 0<r) (hρ : 0<ρ) (hw : r*ρ≤w) (hw₁ : w≤1)
    (hsc : StrongConvexOn univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (out : Option Bool) (Y : V (Option Bool×ι)→V ι)
    (hY : ContDiff ℝ ω Y) (d : Endo (Option Bool×ι)) (x : V (Option Bool×ι))
    (hYn : ‖fderiv ℝ Y x‖≤3*r)
    (hYs : allSplits (coeffTensor (jet (fun y=>includeBlock out (Y y)-d y) x 2))
      (((a:ℝ)*3)*(16*r)^2*(r*ρ)/(r*ρ)^2))
    (hYt : allTests (coeffTensor (jet (fun y=>includeBlock out (Y y)-d y) x 2))
      (fun _ b=>Real.sqrt (energy b)) (((a:ℝ)*3)*(16*r)^2*(r*ρ)/(r*ρ)^2)) :
    ContDiff ℝ ω (padHessian out (scaledPotential U a) w Y) ∧
      secondCuts ρ (padHessian out (scaledPotential U a) w Y) x (528*(a:ℝ)) := by
  let F := scaledPotential U a
  let h := r*ρ
  let P := posteriorForce F w
  let nP := fun z : V ι=>h⁻¹ • P (h • z)
  let A := liftForce out nP
  let T := fun y=>h⁻¹ • includeBlock out (Y y)
  let S := fun y=>includeBlock out (Y y)-d y
  have hh : 0<h := mul_pos hr hρ
  have hw' : 0<w := hh.trans_le hw
  have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hdU a hLip
  have hdF : Differentiable ℝ F :=
    hdU.comp (show Differentiable ℝ (fun v : V ι=>Real.sqrt (a:ℝ) • v) by fun_prop)
  have hFc : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hdF,hLF.continuous⟩
  have hZ : Integrable (fun y=>Real.exp (-F y)) volume :=
    scaled_integrable (show (0:ℝ)<a from ha)
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  have hP : ContDiff ℝ ω P := posteriorForce_contDiff F ha hFc hLF hZ hw'
  have hs : ContDiff ℝ ω (fun z : V ι=>h • z) := by fun_prop
  have hnP : ContDiff ℝ ω nP := (hP.comp hs).const_smul _
  have hA := liftForce_contDiff out nP hnP
  have hD : ContDiff ℝ ω (fderiv ℝ A) := hA.fderiv_right (m:=ω) (by simp)
  have hYi : ContDiff ℝ ω (fun y=>includeBlock out (Y y)) := (includeBlock (ι:=ι) out).contDiff.comp hY
  have hT : ContDiff ℝ ω T := hYi.const_smul _
  have hS : ContDiff ℝ ω S := hYi.sub d.contDiff
  have he (y : V (Option Bool×ι)) : (fderiv ℝ A ∘ T) y=padHessian out F w Y y := by
    let L := h • projectBlock (ι:=ι) out
    let M := h⁻¹ • includeBlock (ι:=ι) out
    have heA : A=M ∘ P ∘ L := by
      funext z
      simp [A,liftForce,nP,L,M,map_smul]
    have hLT : L (T y)=Y y := by
      simp [L,T,map_smul,project_includeBlock,smul_smul,hh.ne']
    have hPder := (hP.differentiable (by simp) (L (T y))).hasFDerivAt
    change fderiv ℝ A (T y)=_
    rw [heA,(M.hasFDerivAt.comp (T y) (hPder.comp (T y) L.hasFDerivAt)).fderiv,hLT]
    ext1 v
    simp [padHessian,P,L,M,smul_smul,hh.ne']
  have hEq : fderiv ℝ A ∘ T=padHessian out F w Y := funext he
  have hAW : ∀ n,0<n →
      allSplits (coeffTensor (jet A (T x) n)) ((a:ℝ)*(2:ℝ)^n) ∧
      allTests (coeffTensor (jet A (T x) n)) (fun _ v=>Real.sqrt (energy v)) ((a:ℝ)*(2:ℝ)^n) := by
    intro n hn
    have hC := normalized_posteriorForce_euclidean_caps hk ha hh hw hw₁ hsc hdU hLip
      x₀ hmode (projectBlock out (T x)) (n:=n) hn
    exact liftForce_euclidean_controls out nP hnP (T x) n (by positivity) hC.1 hC.2
  obtain ⟨hA₂s,hA₂t⟩ := hAW 2 (by decide)
  have ht₂ := (scaled_controls hA₂s hA₂t (a:=2) (by norm_num)).2
  rw [← coeffTensor_smul,show (2:ℝ) • jet A (T x) 2=iteratedFDeriv ℝ 2 A (T x) by
    simp [jet,Nat.factorial,smul_smul]] at ht₂
  have h₂ : firstCuts 1 (fderiv ℝ A) (T x) (8*(a:ℝ)) := by
    apply firstCuts_of_second_force
    simpa only [one_smul,show (2:ℝ)*((a:ℝ)*(2:ℝ)^2)=8*(a:ℝ) by ring] using ht₂
  obtain ⟨hA₃s,hA₃t⟩ := hAW 3 (by decide)
  have ht₃ := (scaled_controls hA₃s hA₃t (a:=6) (by norm_num)).2
  rw [← coeffTensor_smul,show (6:ℝ) • jet A (T x) 3=iteratedFDeriv ℝ 3 A (T x) by
    simp [jet,Nat.factorial,smul_smul]] at ht₃
  have h₃ : secondCuts 1 (fderiv ℝ A) (T x) (48*(a:ℝ)) := by
    change twoCuts₂ _ _
    apply ColdStartV13.V13GainCSecondForce.twoCuts_of_allTests₂
    rw [ColdStartV13.V13GainCSecondForce.sourceCoeff_third]
    simpa only [one_pow,one_smul,show (6:ℝ)*((a:ℝ)*(2:ℝ)^3)=48*(a:ℝ) by ring] using ht₃
  have hTn : ‖ρ • fderiv ℝ T x‖≤3 := by
    have hDer : fderiv ℝ T x = (h⁻¹ • includeBlock out).comp (fderiv ℝ Y x) := by
      have hdy := (hY.differentiable (by simp) x).hasFDerivAt
      have hder := (((includeBlock out).hasFDerivAt.comp x hdy).const_smul h⁻¹).fderiv
      rw [show fderiv ℝ T x = _ from hder]
      ext1 v
      rfl
    have hI : ‖includeBlock (ι:=ι) out‖≤1 := by
      apply opNorm_le_bound _ zero_le_one
      intro v
      rw [includeBlock_norm,one_mul]
    rw [norm_smul,Real.norm_of_nonneg hρ.le,hDer]
    calc
      _ ≤ ρ*(‖h⁻¹ • includeBlock out‖*‖fderiv ℝ Y x‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) hρ.le
      _ ≤ ρ*((h⁻¹*1)*(3*r)) := by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
        gcongr
      _ = _ := by dsimp [h]; field_simp
  have hEq₂ : iteratedFDeriv ℝ 2 (fun y=>includeBlock out (Y y)) x=iteratedFDeriv ℝ 2 S x :=
    ColdStartV13.GainAxisRemoveAffine.iteratedFDeriv_sub_readout
      (fun y=>includeBlock out (Y y)) d (by decide) (hS.of_le (by simp)) x
  have hT2 : iteratedFDeriv ℝ 2 T x = h⁻¹ • iteratedFDeriv ℝ 2 S x := by
    have hYi2 : ContDiffAt ℝ 2 (fun y=>includeBlock out (Y y)) x :=
      hYi.contDiffAt.of_le (by simp)
    rw [show T=fun y=>h⁻¹ • includeBlock out (Y y) from rfl,iteratedFDeriv_const_smul_apply' hYi2,
      hEq₂]
  have hTh : allTests (coeffTensor (ρ^2 • iteratedFDeriv ℝ 2 T x))
      (fun _ b=>Real.sqrt (energy b)) (1536*(a:ℝ)) := by
    let c := ((a:ℝ)*3)*(16*r)^2*h/h^2
    let k := 2*ρ^2*h⁻¹
    have hys : allSplits (coeffTensor (jet S x 2)) c := hYs
    have hyt : allTests (coeffTensor (jet S x 2)) (fun _ b=>Real.sqrt (energy b)) c := hYt
    have hTt := (scaled_controls hys hyt (a:=k) (by positivity)).2
    have hK : k*c=1536*(a:ℝ) := by dsimp [k,c,h]; field_simp; ring
    rw [hK,← coeffTensor_smul] at hTt
    have hq : k • jet S x 2 = ρ^2 • iteratedFDeriv ℝ 2 T x := by
      rw [hT2,jet,smul_smul,smul_smul]
      congr 1
      norm_num [k,Nat.factorial]
      ring
    rw [hq] at hTt
    exact hTt
  have hCH := hessian_chain_second_cuts A T hA hT x ρ
    (show 0≤8*(a:ℝ) by positivity) (show 0≤48*(a:ℝ) by positivity)
    (by norm_num : 0≤(3:ℝ)) (show 0≤1536*(a:ℝ) by positivity)
    h₂ h₃ hTn (center_split_actual T x ρ hTh)
  refine ⟨hEq ▸ hD.comp hT,?_⟩
  rw [hEq] at hCH
  apply twoCuts₂_mono _ hCH
  nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) a.coe_nonneg]

open ColdStartV13.V13GainCombinedRows ColdStartV13.V13GainCSecondForce
open ColdStartV13.V13GainCSecondPrefix ColdStartV13.V13GainCCenterDerivative
open ColdStartV13.V13GainCPadding ColdStartV13.V13GainCOrderedPhysical
open ColdStartV13.V13GainCFirstReadPath ColdStartV13.V13GainPhysicalC
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.V13GainCAngularPath ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.ImplicitRowKernelExact
open private ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce

set_option maxHeartbeats 1600000 in
/-- Physical H₂ and true U₂ on the very same actual ordered signed
center. In particular this is not a pair of independently chosen
existential centers. -/
theorem scheduled_actual_HU_second_rows
    {U : V ι→ℝ} {κ : ℝ} {Ac K N : ℕ}
    (hk : 1≤κ) (hK : 1≤K) (hn : 2≤Precision.n Ac K) (hAc : 5≤Ac)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q Ac K) N r δ)
    (p : ℕ) (L v z : ℝ) (hL : 2≤L) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let a : NNReal := ⟨Precision.a Ac K,(Precision.a_pos hK).le⟩
    let R := VisitScales.R (Precision.q Ac K) (r*δ)
    let t := time p R v
    let θ := tilt R L z
    let ρ := radial t θ
    let g := orderedGain t θ
    let d : GainInput (J:=Bool) (ι:=ι)→L[ℝ] C(UnitInterval,V ι) := gainAffinePath r g
    let w := fun j=>-(r^2) • g j
    let F := scaledPotential U a
    ∃ Y : GainInput (J:=Bool) (ι:=ι)→C(UnitInterval,V ι), ContDiff ℝ ω Y ∧
      (∀ y i, extend (Y y-d y) i = ∫ s,gainKernel w (slope t θ) i s •
        posteriorForce F (extend (width r t θ) s) (extend (Y y) s) ∂pathMeasure) ∧
      (∀ s,
        let H := padHessian (none : Option Bool) F (extend (width r t θ) s)
          (fun y=>extend (Y y) s)
        ContDiff ℝ ω H ∧ ∀ x,secondCuts ρ H x (528*(a:ℝ))) ∧
      (∀ s,
        let U₁ := fun y=>prefixOperator observationMeasure r
          (fun j=>padGain (orderedDg (ι:=ι) t θ j))
          (fun j=>fderiv ℝ (actualPaddedQ F (width r t θ) Y j) y) s
        ContDiff ℝ ω U₁ ∧ ∀ x,secondCuts ρ U₁ x (393216*(a:ℝ)*r^2)) := by
  intro a R t θ ρ g d w F
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr (by linarith : 0<δ)) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have hDisk : t^2+θ^2<1 := (graded_gain_disk p hR hR1 hL hv hz).1
  have hρ : 0<ρ := Real.sqrt_pos.mpr (by linarith : 0<1-t^2-θ^2)
  let W := width r t θ
  have hW (s : ℝ) : r*ρ≤extend W s ∧ extend W s≤1 := (width_bounds hr hr1 hDisk _).2
  have ha : 0<a := Precision.a_pos hK
  have hA8 : (a:ℝ)≤1/128 := scheduled_a_le hK hn hAc
  obtain ⟨Y,hY,hEq,hXY⟩ := scheduled_actual_combined_rows hk hK hn hAc hsc hdU hLip
    x₀ hmode row p L v z hL hv hz
  refine ⟨Y,hY,hEq,?_ ,?_⟩
  · intro s
    let E := ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one s) (M:=V ι)
    let Ys := fun y : X (ι:=ι)=>extend (Y y) s
    let ds := (includeBlock (ι:=ι) (none : Option Bool)).comp (E.comp d)
    have hds (y : X (ι:=ι)) : ds y=includeBlock (none : Option Bool) (extend (d y) s) := rfl
    have hYs : ContDiff ℝ ω Ys := E.contDiff.comp hY
    have hYn (x : X (ι:=ι)) : ‖fderiv ℝ Ys x‖≤3*r :=
      actual_center_derivative_norm hr a.coe_nonneg hA8 (mul_pos hr hρ) g
        (fun u=>orderedGain_bound hDisk.le u) Y (hY.differentiable (by simp)) x s
        ((hXY none x 1 (by decide)).1)
    have hh (x : X (ι:=ι)) : ContDiff ℝ ω (padHessian none F (extend W s) Ys) ∧
        secondCuts ρ (padHessian none F (extend W s) Ys) x (528*(a:ℝ)) := by
      obtain ⟨hs,ht⟩ := ((hXY none x 2 (by decide)).1).2 s
      exact physical_H_secondCuts hk ha hA8 hr hρ (hW s).1 (hW s).2 hsc hdU hLip
        x₀ hmode none Ys hYs ds x (hYn x)
        (by simpa only [rowTensor,Ys,hds,a,t,θ,R,ρ] using hs)
        (by simpa only [rowTensor,Ys,hds,a,t,θ,R,ρ] using ht)
    exact ⟨(hh 0).1,fun x=>(hh x).2⟩
  · intro s
    let η : NNReal := ⟨r*ρ/2,by positivity⟩
    have hWp (j : UnitInterval) : 0<W j := (mul_pos hr hρ).trans_le
      (width_bounds hr hr1 hDisk j).2.1
    have hWη (j : UnitInterval) : 2*(η:ℝ)≤W j := by
      change 2*(r*ρ/2)≤W j
      rw [show 2*(r*ρ/2)=r*ρ by ring]
      exact (width_bounds hr hr1 hDisk j).2.1
    have hLu : LipschitzWith 1 (fderiv ℝ U) := LipschitzWith.of_dist_le_mul
      (fun x y=>by simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using hLip x y)
    have hUc : ContDiff ℝ 1 U := contDiff_one_iff_fderiv.mpr ⟨hdU,hLu.continuous⟩
    have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hdU a hLip
    have hFc : ContDiff ℝ 1 F := hUc.comp (show ContDiff ℝ 1 (fun u : V ι=>Real.sqrt (a:ℝ) • u) by fun_prop)
    have hSF : StrongConvexOn univ ((a:ℝ)*κ⁻¹) F :=
      ColdStartV13.V13PosteriorForce.scaled_strongConvexOn a.coe_nonneg hsc
    have hCV : ConvexOn ℝ univ F := strongConvexOn_zero.mp (hSF.mono (by positivity))
    have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
      scaled_integrable (show (0:ℝ)<a from ha)
        (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
    let μ := observationMeasure
    let dg := orderedDg (ι:=ι) t θ
    let Dg := fun s=>padGain (dg s)
    have hdg : StronglyMeasurable dg := ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas t θ
    have hDg : StronglyMeasurable Dg :=
      ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator hdg stronglyMeasurable_const
    have ht : |t|≤1 := by
      have h : t^2≤(1:ℝ)^2 := by nlinarith [sq_nonneg θ]
      simpa only [abs_one] using sq_le_sq.mp h
    have hθ : |θ|≤1 := by
      have h : θ^2≤(1:ℝ)^2 := by nlinarith [sq_nonneg t]
      simpa only [abs_one] using sq_le_sq.mp h
    obtain ⟨hdgI,hdgMass⟩ := ordered_dg_mass (ι:=ι) t θ ht hθ
    have hdle (j : ℝ) : ‖Dg j‖≤‖dg j‖ :=
      (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) proj_norm_le)
    have hi : Integrable (fun j=>‖Dg j‖) μ :=
      hdgI.mono' hDg.norm.aestronglyMeasurable (Eventually.of_forall fun j=>by simpa using hdle j)
    have hm : (∫ j,‖Dg j‖ ∂μ)≤2 := (integral_mono hi hdgI hdle).trans hdgMass
    have hB₂ (j : ℝ) (x : X (ι:=ι)) :
        secondCuts ρ (fderiv ℝ (actualPaddedQ F W Y j)) x (196608*(a:ℝ)*r) := by
      obtain ⟨hs,ht⟩ := ((hXY none x 3 (by decide)).2).2 j
      have hQeq : actualPaddedQ F W Y j =
          (fun y : GainInput (J:=Bool) (ι:=ι)=>includeBlock (none : Option Bool)
            (posteriorForce F (extend W j) (extend (Y y) j))) := by
        funext y
        rfl
      exact (secondCuts_scaled_source_force (actualPaddedQ F W Y j) x a.coe_nonneg hr hρ
        (by rw [hQeq]; simpa only [rowTensor,sub_zero,W,F,a,t,θ,R,ρ] using hs)
        (by rw [hQeq]; simpa only [rowTensor,sub_zero,W,F,a,t,θ,R,ρ] using ht)).1
    have hh (x : X (ι:=ι)) := physical_path_prefix_second hr.le F ha hFc hCV hLF hZ
      W hWp (R:=η) (by change 0<r*ρ/2; positivity) hWη Y hY Dg hDg hi hm s x
      (fun j=>hB₂ j x)
    exact ⟨(hh 0).1,fun x=>(hh x).2⟩

end
end ColdStartV13.V13GainCSecondHessian
