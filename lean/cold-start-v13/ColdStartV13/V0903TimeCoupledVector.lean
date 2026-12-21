import ColdStartV13.V0903TimeWeakRows
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903TimeCoupledVector
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitTerminalPaddedFrame (C)
open VisitTerminalComplementLift (vec)
open VisitTerminalBetaFlatWeakFrame (Tape Obs line read)
open VisitTerminalBetaFlatWeakVectorField (field)
open VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open VisitFiniteGaussianProjection (TameRatio)
open RelativeDeBruijn (densityLaw)
noncomputable section
variable {J Y : Type*} [Fintype J] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {m : ℕ}
local notation "I" => Option (Fin (m+1))
local notation "X" => vec J
local notation "A" => Tape Y (Option (Fin (m+1))) J
local notation "O" => Obs Y J

/-- The joint clock velocity is converted to the relative array score in
the actual two physical rows. In contrast to two applications of a
single-row formula, the skew mixed Hessian is canceled only after adding
both terms. No factor of the ambient dimension is lost. -/
theorem actual (M : Measure (Y×vec (I×J))) [M.IsAddHaarMeasure] (hm : HasGaussianMass M)
    (f : Y×vec (I×J)→ℝ) (hf : TameRatio f 1) [IsFiniteMeasure (densityLaw M f)]
    (n e dn de : C m) (β σ : ℝ) (hN : inner ℝ n dn=0)
    (hE : inner ℝ e de=0) (hX : inner ℝ e dn+inner ℝ n de=0)
    (φ : O→ℝ) (hφ : ContDiff ℝ 2 φ) (K : ℝ) (hD : ∀y,‖fderiv ℝ φ y‖≤K ∧ ‖fderiv ℝ (fderiv ℝ φ) y‖≤K) :
    let T := read (Y:=Y) n (β • e,σ)
    let μ := (densityLaw M f).prod (stdGaussian X)
    (∫z,fderiv ℝ φ (T z) ((0,line (dn,0) z),line (β • de,0) z) ∂μ)=
      (∫z,fderiv ℝ φ (T z) ((0,field f z dn),field f z (β • de)) ∂μ) := by
  intro T μ
  classical
  let b := stdOrthonormalBasis ℝ X
  let N : X→L[ℝ]O := (inl ℝ (Y×X) X).comp (inr ℝ Y X)
  let P := inr ℝ (Y×X) X
  let value := fun (U:X→L[ℝ]O) (i:Fin (Module.finrank ℝ X)) (x:A)=>fderiv ℝ φ (T x) (U (b i))
  let paired := fun (U:X→L[ℝ]O) (W:A→X) i x=>value U i x*inner ℝ (b i) (W x)
  have iP (U:X→L[ℝ]O) (W:A→X) (iw:Integrable W μ) (i) : Integrable (paired U W i) μ := by
    have cv : Continuous (value U i) := ((hφ.continuous_fderiv (by norm_num)).comp T.continuous).clm_apply continuous_const
    exact ((innerSL ℝ (b i)).integrable_comp iw).bdd_mul cv.aestronglyMeasurable
      (ae_of_all _ fun x=>((fderiv ℝ φ (T x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hD _).1 (norm_nonneg _)))
  have expand (U:X→L[ℝ]O) (W:A→X) (x:A) :
      fderiv ℝ φ (T x) (U (W x))=∑i,paired U W i x := by
    let L := (fderiv ℝ φ (T x)).comp U
    change L (W x)=_
    rw [←b.sum_repr' (W x),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul,smul_eq_mul]
    exact mul_comm _ _
  have flux (a c:A→X) (ia:Integrable a μ) (ic:Integrable c μ) :
      (∫z,fderiv ℝ φ (T z) ((0,a z),c z) ∂μ)=
      ∑i,((∫z,paired N a i z ∂μ)+(∫z,paired P c i z ∂μ)) := by
    have p (x:A) : fderiv ℝ φ (T x) ((0,a x),c x)=∑i, (paired N a i x+paired P c i x) := by
      rw [show ((0,a x),c x)=N (a x)+P (c x) by simp [N,P],map_add,expand,expand,Finset.sum_add_distrib]
    simp_rw [p]
    rw [integral_finsetSum Finset.univ (fun i _=>show Integrable (fun z=>paired N a i z+paired P c i z) μ from
      (iP N a ia i).add (iP P c ic i))]
    exact Finset.sum_congr rfl fun i _=>integral_add (iP N a ia i) (iP P c ic i)
  have both (r:C m) : Integrable (line (Y:=Y) (J:=J) (r,0)) μ ∧ Integrable (fun x:A=>field f x r) μ := by
    have hr := VisitTerminalBetaFlatTrueMoments.actual M hm f hf r r 0
    refine ⟨(line (Y:=Y) (J:=J) (r,0)).integrable_comp hr.1,?_⟩
    simpa only [inv_zero,zero_pow (by decide : 2≠0),zero_smul,sub_zero] using hr.2.2.integrable (by norm_num)
  rw [flux _ _ (both dn).1 (both (β • de)).1,flux _ _ (both dn).2 (both (β • de)).2]
  exact Finset.sum_congr rfl (fun i _=>V0903TimeWeakRows.coupled M hm f hf n e dn de β σ hN hE hX (b i) φ hφ K hD)

end
end ColdStartV13.V0903TimeCoupledVector
#assert_standard_axioms ColdStartV13.V0903TimeCoupledVector.actual
