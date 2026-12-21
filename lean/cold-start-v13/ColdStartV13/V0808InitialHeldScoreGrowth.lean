import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldMatrixCaps
import ColdStartV13.V0808InitialHeldMarkLip
import ColdStartV13.V0808InitialHeldScoreIdentity

/-! Linear growth of each actual paid score in the old three observations.
Only qualitative square-integrability uses the dimension-dependent caps. -/
namespace ColdStartV13.V0808InitialHeldScoreGrowth
open Set Finset MeasureTheory InnerProductSpace
open scoped ENNReal NNReal ContDiff RealInnerProductSpace BigOperators
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitCoefficientBlockExtraction (initialP)
open ColdStartV13.VisitCoefficientConcreteInitial (matrix native)
open ColdStartV13.VisitCoefficientInitialNativePrice (which)
open ColdStartV13.VisitInitialLagMarkedEnergy (mark)
open ColdStartV13.ImplicitRowBlockLift (includeBlock projectBlock)
open ColdStartV13.ImplicitRowBlockHessian (includeBlock_norm)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.V0808DirectPositiveCompression (phi gauss phi_smooth)
open ColdStartV13.V0808DirectPhysicalRows (gaussian tape lag)
open ColdStartV13.V0808InitialThinFalsePrice (paid)
open ColdStartV13.V0808InitialHeldScoreIdentity (square)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Bool×Fin d
local notation "W" => V I
local notation "Op" => W→L[ℝ]W
local notation "Q" => X×(X×X)

def scalar (C : Data d) (t s : ℝ) (k : I) (u : Q) : ℝ :=
  gaussian C t u.1 u.2.1 k+s*inner ℝ u.2.2 (tape C t u.1 u.2.1 k)

theorem square_eq (C : Data d) (t s : ℝ) (u : Q) :
    square C t s u=ENNReal.ofReal (∑ k : I,(scalar C t s k u)^2) := by
  unfold square
  apply congrArg ENNReal.ofReal
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type,Fintype.sum_bool]
  have hF (i : Fin d) : paid C t s u.1 u.2.1 u.2.2 i=scalar C t s (false,i) u := rfl
  have hT (i : Fin d) : lag C t u.1 s u.2.1 u.2.2 i=scalar C t s (true,i) u := rfl
  simp only [hF,hT,add_comm]

private def traceOp : Op→L[ℝ]ℝ :=
  ({ toFun := fun D : Op => LinearMap.trace ℝ W D.toLinearMap
     map_add' := fun a b => by exact map_add _ _ _
     map_smul' := fun c a => by exact map_smul _ _ _ } : Op→ₗ[ℝ]ℝ).toContinuousLinearMap

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (s : ℝ) (k : I) :
    Continuous (scalar C t s k) ∧ ∃ K : ℝ,0≤K ∧
      ∀ q,‖scalar C t s k q‖≤K*(1+‖q‖) := by
  obtain ⟨L,hML⟩ := V0808InitialHeldMarkLip.actual C ht k.1
  let M := fun q : X×X=>mark C.frame t q.1 q.2 (which k.1)
  have hM : LipschitzWith L M := by
    rcases k with ⟨b,i⟩
    cases b <;> exact hML
  let F := matrix C t
  let J : Op→L[ℝ] W := (ContinuousLinearMap.apply ℝ W (basisDir k)).comp
    (ContinuousLinearMap.adjoint : Op≃ₗᵢ[ℝ]Op).toContinuousLinearEquiv.toContinuousLinearMap
  let H : Op := (initialP C.p C.H d).comp (initialP C.p C.H d).adjoint
  let G : W→W := phi F k
  let A := (Fintype.card I:ℝ)^2*(12*priceC C.q*C.a)
  let B := (Fintype.card I:ℝ)^3*(12*priceC C.q*C.a)
  have ha : 0<C.a := C.pars.1
  have hq : 0<C.q := C.frame.q_pos
  have hA : 0≤A := by dsimp [A,priceC]; positivity
  have hB : 0≤B := by dsimp [B,priceC]; positivity
  have hF : ContDiff ℝ 2 F := (native C ht).1.of_le (by simp)
  have hG : ContDiff ℝ 2 G := phi_smooth F hF k
  have hJ (v : W) : fderiv ℝ G v=J.comp (fderiv ℝ F v) := by
    exact ((J.hasFDerivAt).comp v ((hF.differentiable (by norm_num) v).hasFDerivAt)).fderiv
  let A₀ := ‖J‖*A
  let B₀ := ‖traceOp (d:=d)‖*((‖J‖*B)*‖H‖)
  let T₀ := ‖projectBlock (ι:=Fin d) true‖*A₀
  have hA₀ : 0≤A₀ := by dsimp [A₀]; positivity
  have hB₀ : 0≤B₀ := by dsimp [B₀]; positivity
  have hT₀ : 0≤T₀ := by dsimp [T₀]; positivity
  have hGV (v : W) : ‖G v‖≤A₀ :=
    (J.le_opNorm (F v)).trans (mul_le_mul_of_nonneg_left
      (V0808InitialHeldMatrixCaps.actual C ht v).1 (norm_nonneg _))
  have hGD (v : W) : ‖fderiv ℝ G v‖≤‖J‖*B := by
    rw [hJ v]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (V0808InitialHeldMatrixCaps.actual C ht v).2 (norm_nonneg _))
  have htr (v : W) : ‖traceOp ((fderiv ℝ G v).comp H)‖≤B₀ :=
    (traceOp.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hGD v) (norm_nonneg _))) (norm_nonneg _))
  have hTp (v : W) : ‖projectBlock true (G v)‖≤T₀ :=
    ((projectBlock true).le_opNorm (G v)).trans (mul_le_mul_of_nonneg_left (hGV v) (norm_nonneg _))
  let S := fun q : Q=>(q.1,q.2.1)
  let Pack := fun q : Q=>twoBlock (S q)
  let Z := fun q : Q=>q.2.2
  let Bp := fun q : Q=>includeBlock true q.2.1
  have hcS : Continuous S := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hcV : Continuous Pack := twoBlock.continuous.comp hcS
  have hcZ : Continuous Z := continuous_snd.comp continuous_snd
  have hcB : Continuous Bp := (includeBlock true).continuous.comp (continuous_fst.comp continuous_snd)
  let m := fun q : Q=>M (S q) k.2
  let P := fun q : Q=>inner ℝ (Bp q) (G (Pack q))
  let Tr := fun q : Q=>traceOp ((fderiv ℝ G (Pack q)).comp H)
  let Wp := fun q : Q=>inner ℝ (Z q) (projectBlock true (G (Pack q)))
  have hs : scalar C t s k=fun q=>m q-(P q-Tr q)+s*Wp q := rfl
  have hmc : Continuous m := (EuclideanSpace.proj k.2).continuous.comp (hM.continuous.comp hcS)
  have hpc : Continuous P := hcB.inner (hG.continuous.comp hcV)
  have htc : Continuous Tr := traceOp.continuous.comp
    (((hG.continuous_fderiv (by norm_num)).comp hcV).clm_comp continuous_const)
  have hwc : Continuous Wp := hcZ.inner ((projectBlock true).continuous.comp (hG.continuous.comp hcV))
  refine ⟨hs.symm ▸ ((hmc.sub (hpc.sub htc)).add (continuous_const.mul hwc)),?_⟩
  let a := (L:ℝ)+A₀+|s| *T₀
  let b := ‖M (0:X×X)‖+B₀
  have hapos : 0≤a := by dsimp [a]; positivity
  have hbpos : 0≤b := by dsimp [b]; positivity
  refine ⟨a+b,add_nonneg hapos hbpos,fun q=>?_⟩
  have hW : ‖q.2.1‖≤‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
  have hX : ‖q.1‖≤‖q‖ := norm_fst_le q
  have hZ : ‖Z q‖≤‖q‖ := (norm_snd_le q.2).trans (norm_snd_le q)
  have hS : ‖S q‖≤‖q‖ := max_le hX hW
  have hm : ‖m q‖≤(L:ℝ)*‖q‖+‖M (0:X×X)‖ := by
    have h := hM.norm_sub_le (S q) 0
    rw [sub_zero] at h
    exact (PiLp.norm_apply_le (M (S q)) k.2).trans (calc
      ‖M (S q)‖ = ‖(M (S q)-M (0:X×X))+M (0:X×X)‖ := by rw [sub_add_cancel]
      _ ≤ ‖M (S q)-M (0:X×X)‖+‖M (0:X×X)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (h.trans (mul_le_mul_of_nonneg_left hS L.coe_nonneg)) le_rfl)
  have hp : ‖P q‖≤‖q‖*A₀ := by
    apply (norm_inner_le_norm _ _).trans
    have hBp : ‖Bp q‖≤‖q‖ := by simpa only [Bp,includeBlock_norm] using hW
    exact mul_le_mul hBp (hGV _) (norm_nonneg _) (norm_nonneg _)
  have hw : ‖s*Wp q‖≤|s| *(‖q‖*T₀) := by
    rw [norm_mul,Real.norm_eq_abs s]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul hZ (hTp _) (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)
  rw [hs]
  calc
    _ ≤ ‖m q‖+(‖P q‖+‖Tr q‖)+‖s*Wp q‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))) le_rfl)
    _ ≤ ((L:ℝ)*‖q‖+‖M (0:X×X)‖)+(‖q‖*A₀+B₀)+|s| *(‖q‖*T₀) :=
      add_le_add (add_le_add hm (add_le_add hp (htr _))) hw
    _ = a*‖q‖+b := by dsimp [a,b]; ring
    _ ≤ _ := by nlinarith only [hapos,mul_nonneg hbpos (norm_nonneg q)]
end
end ColdStartV13.V0808InitialHeldScoreGrowth
#assert_standard_axioms ColdStartV13.V0808InitialHeldScoreGrowth.square_eq
#assert_standard_axioms ColdStartV13.V0808InitialHeldScoreGrowth.actual
#print axioms ColdStartV13.V0808InitialHeldScoreGrowth.actual
