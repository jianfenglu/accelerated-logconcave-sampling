import ColdStartV13.ClockTableHessian
import ColdStartV13.RegSpaceOperatorNorm
import ColdStartV13.VisitFreshInitialPricing
namespace ColdStartV13.VisitFreshRootHigher
open Set MeasureTheory
open ColdStartV13.ImplicitRowMap ColdStartV13.ClockTableHessian ColdStartV13.ImplicitInverseHessian
open scoped NNReal ContDiff BigOperators
noncomputable section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
structure Price (f : E→F) (L M : NNReal) : Prop where
  diff : Differentiable ℝ f
  lip : LipschitzWith L f
  dlip : LipschitzWith M (fderiv ℝ f)
theorem Price.comp {f : F→G} {g : E→F} {L M l m : NNReal} (hf : Price f L M) (hg : Price g l m) :
    Price (f∘g) (L*l) (L*m+M*l^2) := by
  obtain ⟨hdf,hL,hM⟩ := hf
  obtain ⟨hdg,hl,hm⟩ := hg
  refine ⟨hdf.comp hdg,hL.comp hl,?_⟩
  let D := fun x : E => fderiv ℝ f (g x)
  let P := fun x : E => fderiv ℝ g x
  have hval (x : E) : fderiv ℝ (f∘g) x = (D x).comp (P x) :=
    ((hdf (g x)).hasFDerivAt.comp x (hdg x).hasFDerivAt).fderiv
  have hD (x y : E) : (D x).comp (P x)-(D y).comp (P y) =
      (D x).comp (P x-P y)+(D x-D y).comp (P y) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply,map_sub]
    abel
  have hDf (x : E) : ‖D x‖≤L := (hdf (g x)).hasFDerivAt.le_of_lipschitz hL
  have hDg (x : E) : ‖P x‖≤l := (hdg x).hasFDerivAt.le_of_lipschitz hl
  refine LipschitzWith.of_dist_le_mul fun x y=> ?_
  rw [dist_eq_norm,dist_eq_norm,hval,hval,hD]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ ‖D x‖*‖P x-P y‖+‖D x-D y‖*‖P y‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (L:ℝ)*((m:ℝ)*‖x-y‖)+(M:ℝ)*((l:ℝ)*‖x-y‖)*(l:ℝ) := by
      gcongr
      · exact hDf _
      · exact hm.norm_sub_le x y
      · exact (hM.norm_sub_le (g x) (g y)).trans
          (mul_le_mul_of_nonneg_left (hl.norm_sub_le x y) M.coe_nonneg)
      · exact hDg _
    _ = _ := by push_cast; ring

theorem Price.add {f g : E→F} {L l M m : NNReal} (hf : Price f L M) (hg : Price g l m) :
    Price (f+g) (L+l) (M+m) := by
  obtain ⟨hdf,hL,hM⟩ := hf
  obtain ⟨hdg,hl,hm⟩ := hg
  refine ⟨hdf.add hdg,hL.add hl,?_⟩
  have h : fderiv ℝ (f+g) = fderiv ℝ f+fderiv ℝ g := funext fun x =>
    ((hdf x).hasFDerivAt.add (hdg x).hasFDerivAt).fderiv
  rw [h]
  exact hM.add hm

theorem Price.sub {f g : E→F} {L l M m : NNReal} (hf : Price f L M) (hg : Price g l m) :
    Price (f-g) (L+l) (M+m) := by
  obtain ⟨hdf,hL,hM⟩ := hf
  obtain ⟨hdg,hl,hm⟩ := hg
  refine ⟨hdf.sub hdg,hL.sub hl,?_⟩
  have h : fderiv ℝ (f-g) = fderiv ℝ f-fderiv ℝ g := funext fun x =>
    ((hdf x).hasFDerivAt.sub (hdg x).hasFDerivAt).fderiv
  rw [h]
  exact hM.sub hm


theorem Price.linear (A : E→L[ℝ]F) {L : NNReal} (h : ‖A‖ ≤ L) : Price A L 0 := by
  refine ⟨A.differentiable,A.lipschitzWith.weaken (NNReal.coe_le_coe.mp h),?_⟩
  have he : (fderiv ℝ (⇑A)) = fun _ => A := funext fun _ => A.hasFDerivAt.fderiv
  rw [he]
  exact LipschitzWith.const _
theorem Price.enlarge {f : E→F} {L M l m : NNReal} (h : Price f L M)
   (hl : L≤l) (hm : M≤m) : Price f l m := ⟨h.diff,h.lip.weaken hl,h.dlip.weaken hm⟩
theorem Price.pi' {I : Type*} [Fintype I] {f : I→E→F} {L M : NNReal}
    (hf : ∀ i,Price (f i) L M) : Price (fun x => fun i => f i x) L M := by
  have hd (i : I) := (hf i).diff
  refine ⟨differentiable_pi.mpr hd,?_,?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => (hf i).lip.norm_sub_le x y)
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,fderiv_pi (fun i => hd i x),fderiv_pi (fun i => hd i y)]
    have he : (ContinuousLinearMap.pi (fun i => fderiv ℝ (f i) x)) -
        (ContinuousLinearMap.pi (fun i => fderiv ℝ (f i) y)) =
        ContinuousLinearMap.pi (fun i => fderiv ℝ (f i) x-fderiv ℝ (f i) y) := by
      ext z i
      rfl
    rw [he]
    exact ContinuousLinearMap.norm_pi_le_of_le (fun i => (hf i).dlip.norm_sub_le x y) (by positivity)
variable {I : Type*} [Fintype I]
theorem diag_price {f : I→E→E} {a m : NNReal} (hf : ∀ i, Price (f i) a m) :
    Price (diagForce f) a m := by
  apply Price.pi'
  intro i
  let pr : (I→E)→L[ℝ] E := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => E) i
  have hpr : ‖pr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => (norm_le_pi_norm v i).trans_eq (one_mul _).symm)
  change Price ((f i) ∘ pr) a m
  simpa only [mul_one,mul_zero,one_pow,zero_add] using (hf i).comp (Price.linear pr (L:=1) hpr)
def weightedCLM (w : I→ℝ) : (I→E) →L[ℝ] E := ∑ i, w i • ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I=>E) i
theorem weighted_norm (w : I→ℝ) : ‖weightedCLM (E:=E) w‖ ≤ ∑ i, |w i| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  intro z
  simp only [weightedCLM,sum_apply,smul_apply,ContinuousLinearMap.proj_apply]
  calc _ ≤ ∑ i, ‖w i • z i‖ := norm_sum_le .. 
       _ ≤ ∑ i, |w i| * ‖z‖ := Finset.sum_le_sum fun i _ => by
         rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (abs_nonneg _)
       _ = _ := (Finset.sum_mul ..).symm
theorem feedback_price {f : I→E→E} {a m L : NNReal} (hf : ∀ i,Price (f i) a m)
    (A : I→I→ℝ) (hr : ∀ i, ∑ j, |A i j| ≤ (L:ℝ)) :
    Price (feedback A f) (L*a) (L*m) := by
  have hW : ‖rowMatrixCLM (E:=E) A‖ ≤ L :=
    ContinuousLinearMap.norm_pi_le_of_le (fun i => (weighted_norm (E:=E) (A i)).trans (hr i)) L.coe_nonneg
  have he : feedback A f = (rowMatrixCLM A) ∘ diagForce f := by
    funext v i
    simp [feedback,rowMatrixCLM,diagForce,ContinuousLinearMap.proj_apply]
  rw [he]
  simpa only [zero_mul,add_zero] using (Price.linear _ hW).comp (diag_price hf)

variable [CompleteSpace E]
/-- Quantitative global derivative-Lipschitz bound for the actual table
fixed point. Uniform in the array cardinality (uses the max row sum). -/
theorem solve_price {f : I→E→E} {a m L : NNReal} (hf : ∀ i,Price (f i) a m)
    (A : I→I→ℝ) (hr : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hc : a*L<1) (hsmall : (a:ℝ)*L≤1/2) (hsf : ∀ i, ContDiff ℝ 1 (f i)) :
    Price (solve A f (fun i => (hf i).lip) hr hc) 2 (8*(L*m)) := by
  let S := solve A f (fun i => (hf i).lip) hr hc
  let R := residual A f
  have hfb := feedback_price hf A hr
  have hid : Price (id : (I→E)→(I→E)) 1 0 :=
    Price.linear (ContinuousLinearMap.id ℝ (I→E)) (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ (I→E)‖≤1)
  have hReq : R=(id : (I→E)→(I→E))-feedback A f := by funext d i; rfl
  have hR : Price R (1+L*a) (L*m) := by rw [hReq]; simpa only [zero_add] using hid.sub hfb
  have hS : Differentiable ℝ S := (solve_contDiff A f (fun i => (hf i).lip) hsf one_ne_zero hr hc).differentiable one_ne_zero
  have hSL : LipschitzWith 2 S := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    have h := solve_dist_bound A f (fun i => (hf i).lip) hr hc x y
    refine h.trans ((div_le_iff₀ (show 0<1-(a:ℝ)*L by linarith)).2 ?_)
    have h1 : 1/2 ≤ 1-(a:ℝ)*L := by linarith
    have ht := mul_le_mul_of_nonneg_left h1 (show 0≤2*‖x-y‖ by positivity)
    norm_num only [NNReal.coe_ofNat]
    linarith
  refine ⟨hS,hSL,?_⟩
  simpa only [show (2:NNReal)^3=8 by norm_num] using
    inverse_derivative_lipschitz (R:=R) (S:=S) (fun d => residual_solve A f (fun i => (hf i).lip) hr hc d) (fun d => solve_residual A f (fun i => (hf i).lip) hr hc d) hR.diff hS hSL hR.dlip

def inputCLM (s : I→ℝ) : (E×E)→L[ℝ](I→E) := ContinuousLinearMap.pi
  (fun i => ContinuousLinearMap.fst ℝ E E + s i • ContinuousLinearMap.snd ℝ E E)
omit [CompleteSpace E] in
theorem input_norm (s : I→ℝ) (hs : ∀ i, |s i|≤1) : ‖inputCLM (E:=E) s‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  change ‖z.1+s i • z.2‖≤ _
  calc _ ≤ ‖z.1‖+‖s i • z.2‖ := norm_add_le .. 
       _ ≤ ‖z‖+1*‖z‖ := by
         rw [norm_smul,Real.norm_eq_abs]
         exact add_le_add (norm_fst_le z) (mul_le_mul (hs i) (norm_snd_le z) (norm_nonneg _) zero_le_one)
       _ = _ := by ring
theorem momentum_hessian_price (A : I→I→ℝ) (s w : I→ℝ) (f : I→E→E)
    {a m : NNReal} (ha : a≤1) (hf : ∀ i,Price (f i) a m) (hsf : ∀ i,ContDiff ℝ 1 (f i))
    (hr : ∀ i, ∑ j, |A i j|≤((1/2:NNReal):ℝ)) (hc : a*(1/2:NNReal)<1)
    (hs : ∀ i, |s i|≤1) (hw : ∑ j, |w j|≤1/2) :
    let Y := solve A f (fun i => (hf i).lip) hr hc
    let Q := (weightedCLM (E:=E) w) ∘ (diagForce f) ∘ Y ∘ inputCLM s
    LipschitzWith (16*m) (fderiv ℝ ((ContinuousLinearMap.snd ℝ E E : (E×E)→E)-Q)) ∧
    LipschitzWith (16*m) (fderiv ℝ ((ContinuousLinearMap.snd ℝ E E : (E×E)→E)+Q)) := by
  intro Y Q
  have hsmall : (a:ℝ)*((1/2:NNReal):ℝ) ≤ 1/2 := by
    norm_num; exact_mod_cast ha
  have hY := solve_price hf A hr hc hsmall hsf
  have hR := Price.linear (inputCLM (E:=E) s) (L:=2) (by simpa using input_norm (E:=E) s hs)
  have hW := Price.linear (weightedCLM (E:=E) w) (L:=(1/2:NNReal)) (by simpa using (weighted_norm (E:=E) w).trans hw)
  have hQ := hW.comp ((diag_price hf).comp (hY.comp hR))
  have hsn := Price.linear (ContinuousLinearMap.snd ℝ E E) (L:=1) (ContinuousLinearMap.opNorm_le_bound _
    zero_le_one (fun z => (norm_snd_le z).trans_eq (one_mul _).symm))
  have hk : 0 + ((1/2:NNReal) * (a * (2 * 0 + 8 * (1/2 * m) * 2^2) + m * (2 * 2)^2) + 0 * (a * (2 * 2))^2) ≤ 16*m := by
    apply NNReal.coe_le_coe.mp
    push_cast
    have h : (a:ℝ)*(m:ℝ) ≤ 1*(m:ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast ha) m.coe_nonneg
    linarith
  exact ⟨(hsn.sub hQ).dlip.weaken hk,(hsn.add hQ).dlip.weaken hk⟩

open ColdStartV13.VisitFreshInitialPricing ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonTableBounds ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonMomentStep
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.Precision ColdStartV13.GainHessianForce

/-- Uniform center-and-tape Hessian price for the true original Gaussian
fresh momentum and its actual inverse. No block row, force-Hessian bound,
chart-Hessian bound, implicit solver, or orientation is postulated. -/
theorem actual_initial_hessian_price {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀≤U x) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    ∃ e : Space d → Space d ≃ Space d,
       (∀ x z, e x z = z - ∑ j, primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve x z j)) ∧
       ∀ z : Space d × Space d,
       ‖fderiv ℝ (fderiv ℝ (fun y : Space d×Space d => e y.1 y.2)) z‖ ≤ 256*a A K ∧
       ‖fderiv ℝ (fderiv ℝ (fun y : Space d×Space d => (e y.1).symm y.2)) z‖ ≤ 256*a A K := by
  intro p F hp
  let w := primitiveWeight p hp v
  let f := fun j : Clock p => F.force (rootRadius p j)
  have hL : (F.lip:ℝ) = a A K := by
    unfold F posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = t
    rcases t with ⟨_,_,_,_,_,_,_⟩
    rfl
  have heF : F.force = meanForce (gibbs (scaledPotential U (a A K))) (scaledPotential U (a A K)) := by
    unfold F posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = t
    rcases t with ⟨_,_,_,_,_,_,_⟩
    rfl
  have ha : (F.lip:ℝ)≤1 := by
    rw [hL]
    have h := scheduled_row_inputs hA hK hdy hCut
    exact pow_le_one₀ h.2.1.le (h.2.2.1.trans (by norm_num))
  have hhalf : ((1/2:NNReal):ℝ) = 1/2 := by norm_num
  have hrow (i : Clock p) : ∑ j, |rootMatrix p i j| ≤ ((1/2:NNReal):ℝ) := by
    rw [hhalf]; exact (genuine_root_rows p hp hv i).1.trans (by norm_num)
  have hrow' (i : Clock p) : ∑ j, |adjusted (rootMatrix p) (clockTime p) w i j| ≤ ((1/2:NNReal):ℝ) := by
    rw [hhalf]; exact (genuine_root_rows p hp hv i).2
  have hc : F.lip*(1/2:NNReal)<1 := by
    apply NNReal.coe_lt_coe.mp
    rw [NNReal.coe_mul,hhalf,NNReal.coe_one]; linarith
  let e := momentumEquiv (rootMatrix p) (clockTime p) w f F.root_force_lip hrow hrow' hc
  have hs (i : Clock p) : |clockTime p i| ≤ 1 := by
    have h := node_mem_unitInterval ((2^p)^2) i
    rw [clockTime,abs_of_nonneg (by linarith [h.1])]
    linarith [h.2]
  have htmp := a_pos (A:=A) (K:=K) (by omega : 1≤K)
  have h₂ (i : Clock p) : ContDiff ℝ 2 (f i) := by
    dsimp only [f]; rw [heF]
    exact actual_physical_force_smooth hk htmp hU hSC hLip x₀ hmode _ (rootRadius_bounds p i).1 2
  have hm (i : Clock p) : Price (f i) F.lip (16*F.lip) := by
    refine ⟨(h₂ i).differentiable (by norm_num : (2:ℕ∞ω) ≠ 0),F.root_force_lip i,?_⟩
    apply lipschitzWith_of_nnnorm_fderiv_le ((h₂ i).fderiv_right (m:=1) (by norm_num)).differentiable_one
    intro y
    apply NNReal.coe_le_coe.mp
    have hcut : (1/2:ℝ) ≤ rootRadius p i := by
      unfold rootRadius
      have h := node_mem_unitInterval ((2^p)^2) i
      apply Real.le_sqrt_of_sq_le
      nlinarith only [h.1,h.2,mul_nonneg h.1 (sub_nonneg.mpr h.2)]
    let r := rootRadius p i
    have h3 := v13_force_hessian_norm hk htmp (rootRadius_bounds p i).1 (rootRadius_bounds p i).2 hU hSC hLip x₀ hmode y
    change ‖fderiv ℝ (fderiv ℝ (F.force r)) y‖ ≤ _
    rw [heF,NNReal.coe_mul,hL]
    refine h3.trans ((div_le_iff₀ (rootRadius_bounds p i).1).2 ?_)
    norm_num only [NNReal.coe_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_left hcut htmp.le]
  have h₁ (i : Clock p) := (h₂ i).of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  let C := (256:ℝ)*a A K
  have hfor := (momentum_hessian_price (rootMatrix p) (clockTime p) w f (NNReal.coe_le_coe.mp ha) hm h₁ hrow hc hs
    (primitive_row_l1 p hp hv)).1
  have hinv := (momentum_hessian_price (adjusted (rootMatrix p) (clockTime p) w) (clockTime p) w f
    (NNReal.coe_le_coe.mp ha) hm h₁ hrow' hc hs (primitive_row_l1 p hp hv)).2
  have heval (u : Clock p→Space d) : weightedCLM w (diagForce f u) = weightRead w f u := by
    simp only [weightedCLM,diagForce,weightRead,sum_apply,smul_apply,ContinuousLinearMap.proj_apply]
  let Y := solve (rootMatrix p) f F.root_force_lip hrow hc
  let Y' := solve (adjusted (rootMatrix p) (clockTime p) w) f F.root_force_lip hrow' hc
  let R := inputCLM (E:=Space d) (clockTime p)
  have hforF : (ContinuousLinearMap.snd ℝ (Space d) (Space d) : Space d×Space d → Space d) -
      (weightedCLM w) ∘ diagForce f ∘ Y ∘ R = fun z : Space d×Space d => e z.1 z.2 := by
    funext z
    change z.2 - weightedCLM w (diagForce f (Y (R z))) = _
    rw [heval]; rfl
  have hinvF : (ContinuousLinearMap.snd ℝ (Space d) (Space d) : Space d×Space d → Space d) +
      (weightedCLM w) ∘ diagForce f ∘ Y' ∘ R = fun z : Space d×Space d => (e z.1).symm z.2 := by
    funext z
    change z.2 + weightedCLM w (diagForce f (Y' (R z))) = _
    rw [heval]; rfl
  rw [hforF] at hfor
  rw [hinvF] at hinv
  refine ⟨e,?_,fun z => ?_⟩
  · intro x z
    have he := residual_solve (rootMatrix p) f F.root_force_lip F.root_row F.root_contract (rootRight p x z)
    have hh : Y (right (clockTime p) x z) = F.rootSolve x z := by
      change solve (rootMatrix p) f F.root_force_lip hrow hc (rootRight p x z) = _
      rw [←he,solve_residual]; rfl
    change z-weightRead w f (Y _) = _
    rw [hh]; rfl
  · have h := norm_fderiv_le_of_lipschitz ℝ (x₀:=z) hfor
    have h' := norm_fderiv_le_of_lipschitz ℝ (x₀:=z) hinv
    constructor <;> (first | exact h.trans_eq (by push_cast; rw [hL];ring) | exact h'.trans_eq (by push_cast; rw [hL];ring))


/-- Extract the derivative of the genuine tape Jacobian, holding the
entering center fixed. The insertion (0,v) into the joint tangent space
has norm at most one, even when a factor is zero-dimensional. -/
theorem tapeJacobian_bound {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (ψ : X×B→B) (h : ContDiff ℝ 2 ψ) (p : X×B) :
    let D := fun q : X×B => fderiv ℝ (fun u => ψ (q.1,u)) q.2
    ContDiff ℝ 1 D ∧ ‖fderiv ℝ D p‖ ≤ ‖fderiv ℝ (fderiv ℝ ψ) p‖ := by
  intro D
  let I := ContinuousLinearMap.inr ℝ X B
  let J := (ContinuousLinearMap.compL ℝ B (X×B) B).flip I
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simp [I])
  have hJ : ‖J‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro C
    change ‖C.comp I‖ ≤ _
    exact (C.opNorm_comp_le I).trans ((mul_le_mul_of_nonneg_left hI (norm_nonneg _)).trans_eq (by ring))
  have he : D = J ∘ fderiv ℝ ψ := by
    funext z
    have hi : HasFDerivAt (fun u : B => (z.1,u)) I z.2 := (hasFDerivAt_const (x:=z.2) z.1).prodMk (hasFDerivAt_id _)
    exact ((h.differentiable (by norm_num : (2:ℕ∞ω)≠0) z).hasFDerivAt.comp z.2 hi).fderiv
  rw [he]
  have hd := h.fderiv_right (m:=1) (by norm_num)
  refine ⟨J.contDiff.comp hd,?_⟩
  rw [(J.hasFDerivAt.comp p (hd.differentiable_one p).hasFDerivAt).fderiv]
  exact (J.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_right hJ (norm_nonneg _)).trans_eq (one_mul _))

#print axioms tapeJacobian_bound
#print axioms actual_initial_hessian_price
#print axioms solve_price
end
end ColdStartV13.VisitFreshRootHigher