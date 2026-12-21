import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0903PhysicalTimeFrame
import ColdStartV13.VisitTerminalBetaFlatTrueMoments
import ColdStartV13.VisitTerminalBoundedIBP
import ColdStartV13.MovingOrthogonalVelocity

namespace ColdStartV13.V0903TimeWeakRows
open Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap Filter
open ColdStartV13.VisitTerminalPaddedFrame (C act ncol)
open ColdStartV13.VisitTerminalComplementLift (vec)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (Tape Obs line dir read read_apply line_dir adjoint_lift)
open ColdStartV13.VisitTerminalBetaFlatWeakScore (source)
open ColdStartV13.VisitTerminalBetaFlatWeakVectorField (field inner_eq)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalReadGeometry (ip2)
open scoped Topology
noncomputable section
variable {J Y : Type*} [Fintype J] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {m : ℕ}
local notation "I" => Option (Fin (m+1))
local notation "X" => vec J
local notation "A" => Tape Y (Option (Fin (m+1))) J
local notation "O" => Obs Y J

/-- Weak duality on an arbitrary physical array direction. No fake tangent
hypothesis is imposed. The nonzero derivative of the observed test must be
kept until the contributions of the N and O rows are combined. -/
theorem direction (M : Measure (Y×vec (I×J))) [M.IsAddHaarMeasure] (hm : HasGaussianMass M)
    (f : Y×vec (I×J)→ℝ) (hf : TameRatio f 1) [IsFiniteMeasure (densityLaw M f)]
    (T : A→L[ℝ]O) (r : C m) (q : X) (φ : O→ℝ) (hφ : ContDiff ℝ 1 φ)
    (K : ℝ) (hK : ∀y,‖φ y‖≤K ∧ ‖fderiv ℝ φ y‖≤K) :
    let μ := (densityLaw M f).prod (stdGaussian X)
    let d := (r,(0:ℝ))
    (∫z,φ (T z)*inner ℝ q (line d z) ∂μ) =
      (∫z,φ (T z)*inner ℝ q (field f z r) ∂μ) +
      ∫z,fderiv ℝ φ (T z) (T (dir d q)) ∂μ := by
  intro μ d
  let N := M.prod (volume : Measure X)
  let : N.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure M (volume : Measure X)
  let F := pairDensity (E:=X) f
  let B := fun z : A=>inner ℝ q (line d z)
  let S := fun z : A=>inner ℝ q (field f z r)
  have hfP := (VisitTerminalBetaTameLogGradient.actual f hf).1
  have hP : μ=densityLaw N F := VisitTerminalBetaFlatFreshLaw.actual M f hf.1.continuous.measurable (fun x=>(hfP x).le)
  let : IsFiniteMeasure (densityLaw N F) := hP ▸ (inferInstance : IsFiniteMeasure μ)
  have hR := VisitTerminalBetaFlatTrueMoments.actual M hm f hf r r 0
  have idI : Integrable (fun z : A=>z) μ := hR.1
  have rI : Integrable (fun z : A=>field f z r) μ := by
    have e := hR.2.2
    simpa only [inv_zero,zero_pow (by decide : 2≠0),zero_smul,sub_zero] using e.integrable (by norm_num)
  have sI : Integrable S μ := (innerSL ℝ q).integrable_comp rI
  have bI : Integrable B μ := ((innerSL ℝ q).comp (line d)).integrable_comp idI
  have fr := VisitTerminalBetaAppendOldGaussianTame.source (E:=X) f hf
  have fP := (VisitTerminalBetaTameLogGradient.actual F fr).1
  have eS (z : A) : S z=fderiv ℝ (log ∘ F) z (dir d q)+B z :=
    (inner_eq f z r q).trans ((VisitTerminalBetaFlatWeakScore.cancel f hf.1.differentiable_one hfP z d q).symm)
  have R := VisitTerminalBoundedIBP.tested N F fP fr.1.differentiable_one T (dir d q) φ hφ K hK
    B S (hP ▸ sI) (hP ▸ bI) eS
  dsimp only at R
  rw [←hP] at R
  have iPS : Integrable (fun z=>φ (T z)*S z) μ :=
    sI.bdd_mul ((hφ.continuous.comp T.continuous).aestronglyMeasurable)
      (ae_of_all _ (fun z=>(hK (T z)).1))
  rw [VisitTerminalTestedScore.tested_cond μ T T.continuous.measurable φ hφ.continuous.measurable S sI iPS] at R
  change _=(∫z,φ (T z)*B z ∂μ)-(∫z,φ (T z)*S z ∂μ) at R
  change _=(∫z,φ (T z)*S z ∂μ)+_
  linarith

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- On the physical moving rows, the test Hessian terms cancel in pairs,
not coordinate-by-coordinate by a false tangent assertion. -/
theorem skew (n e dn de : C m) (β σ : ℝ) (hN : inner ℝ n dn=0)
    (hE : inner ℝ e de=0) (hX : inner ℝ e dn+inner ℝ n de=0) (q : X)
    (φ : O→ℝ) (hφ : ContDiff ℝ 2 φ) (y : O) :
    let T := read (Y:=Y) n (β • e,σ)
    let N : O := ((0,q),0)
    let P : O := ((0,0),q)
    fderiv ℝ (fun a=>fderiv ℝ φ a N) y (T (dir (dn,0) q))+
      fderiv ℝ (fun a=>fderiv ℝ φ a P) y (T (dir (β • de,0) q))=0 := by
  intro T N P
  let k := β*inner ℝ e dn
  have nz : inner ℝ n (β • de) = -k := by rw [real_inner_smul_right]; dsimp [k]; nlinarith only [congrArg (β*·) hX]
  have eqN : T (dir (dn,0) q)=k • P := by
    rw [show T=read n (β • e,σ) from rfl,read_apply,line_dir]
    change ((0,(VisitTerminalComplementLift.lift n).adjoint (VisitTerminalComplementLift.lift dn q)),_) = _
    rw [adjoint_lift,hN,zero_smul]
    simp [ip2,P,k,real_inner_smul_left]
  have eqP : T (dir (β • de,0) q)=(-k) • N := by
    rw [show T=read n (β • e,σ) from rfl,read_apply,line_dir]
    change ((0,(VisitTerminalComplementLift.lift n).adjoint (VisitTerminalComplementLift.lift (β • de) q)),_) = _
    rw [adjoint_lift,nz]
    simp [ip2,N,real_inner_smul_left,real_inner_smul_right,hE]
  have jet (v u : O) : fderiv ℝ (fun a=>fderiv ℝ φ a v) y u=fderiv ℝ (fderiv ℝ φ) y u v := by
    have h := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y
      ((hφ.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt
    exact congrArg (fun f : O→L[ℝ]ℝ=>f u) h.fderiv
  rw [eqN,eqP,jet,jet,map_smul,map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  rw [hφ.contDiffAt.isSymmSndFDerivAt (x:=y) (by norm_num) P N]
  ring

/-- The true law converts the two raw time-row velocities to their projected
relative-score velocities jointly.  In particular the antisymmetric part is
not discarded from the two separate directional tests. -/
theorem coupled (M : Measure (Y×vec (I×J))) [M.IsAddHaarMeasure] (hm : HasGaussianMass M)
    (f : Y×vec (I×J)→ℝ) (hf : TameRatio f 1) [IsFiniteMeasure (densityLaw M f)]
    (n e dn de : C m) (β σ : ℝ) (hN : inner ℝ n dn=0)
    (hE : inner ℝ e de=0) (hX : inner ℝ e dn+inner ℝ n de=0) (q : X)
    (φ : O→ℝ) (hφ : ContDiff ℝ 2 φ) (K : ℝ) (hD : ∀y,‖fderiv ℝ φ y‖≤K ∧ ‖fderiv ℝ (fderiv ℝ φ) y‖≤K) :
    let T := read (Y:=Y) n (β • e,σ)
    let N : O := ((0,q),0)
    let P : O := ((0,0),q)
    let g := fun v : O=>fun y=>fderiv ℝ φ y v
    let μ := (densityLaw M f).prod (stdGaussian X)
    let r := (dn,(0:ℝ))
    let v := (β • de,(0:ℝ))
    (∫z,g N (T z)*inner ℝ q (line r z) ∂μ)+(∫z,g P (T z)*inner ℝ q (line v z) ∂μ)=
      (∫z,g N (T z)*inner ℝ q (field f z dn) ∂μ)+(∫z,g P (T z)*inner ℝ q (field f z (β • de)) ∂μ) := by
  intro T N P g μ r v
  have cg (w : O) : ContDiff ℝ 1 (g w) :=
    (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (hφ.fderiv_right (m:=1) (by norm_num))
  have J (w : O) (y : O) : fderiv ℝ (g w) y=(ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ φ) y) := by
    exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y ((hφ.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt).fderiv
  have bg (w y : O) : ‖g w y‖≤K*‖w‖ ∧ ‖fderiv ℝ (g w) y‖≤K*‖w‖ := by
    refine ⟨((fderiv ℝ φ y).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hD y).1 (norm_nonneg _)),?_⟩
    have hEval : ‖ContinuousLinearMap.apply ℝ ℝ w‖≤‖w‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro L
      simpa only [ContinuousLinearMap.apply_apply,mul_comm] using L.le_opNorm w
    rw [J]; calc
      _≤‖ContinuousLinearMap.apply ℝ ℝ w‖*‖fderiv ℝ (fderiv ℝ φ) y‖ := opNorm_comp_le _ _
      _≤‖w‖*K := mul_le_mul hEval (hD y).2 (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _)
      _=_ := mul_comm _ _
  have a := direction M hm f hf T dn q (g N) (cg N) (K*‖N‖) (bg N)
  have b := direction M hm f hf T (β • de) q (g P) (cg P) (K*‖P‖) (bg P)
  have c : (∫z,fderiv ℝ (g N) (T z) (T (dir r q)) ∂μ)=
      -(∫z,fderiv ℝ (g P) (T z) (T (dir v q)) ∂μ) := by
    rw [←integral_neg]
    exact integral_congr_ae (ae_of_all _ fun z=>eq_neg_of_add_eq_zero_left (skew n e dn de β σ hN hE hX q φ hφ (T z)))
  dsimp only at a b
  rw [a,b,c]; ring

end
end ColdStartV13.V0903TimeWeakRows
#print axioms ColdStartV13.V0903TimeWeakRows.direction
#print axioms ColdStartV13.V0903TimeWeakRows.skew
#assert_standard_axioms ColdStartV13.V0903TimeWeakRows.coupled
