import ColdStartV13.V0808DirectFourthNativeGeometry
import ColdStartV13.V0808InitialHeldScheduledCEFace
import ColdStartV13.VisitGaussianDirection

/-! The native physical multiplier is a restriction of the whole
original inverse root chart derivative. Its qualitative unit bound
uses the sealed ambient inverse bound only, not the quantitative H
or signed adjoint route. -/
namespace ColdStartV13.V0808MixedT4RawNativeMultiplier
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space lift_isometry)
open ColdStartV13.VisitSparePhysical (basis_unit)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitGaussianDirection (sampleLength_small)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitFullArrayChart (rowEquiv read_replaceRow replaceRow)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => X→L[ℝ]X

def injectRoot (D : Inputs d) : X→L[ℝ]D.Ambient :=
  (0 : X→L[ℝ]X).prod D.rootMap

def readRoot (D : Inputs d) : D.Ambient→L[ℝ]X :=
  D.rootMap.adjoint.comp (snd ℝ X D.Erased)

def chosen (D : Inputs d) (E : D.Ambient≃D.Ambient) (r : X×D.Erased) : Op :=
  sampleLength (1/16) D.g₁ D.g₂ •
    ((readRoot D).comp (fderiv ℝ E.symm (r.1,r.2))).comp (injectRoot D)

theorem root_contracts (D : Inputs d) : ‖injectRoot D‖≤1 ∧ ‖readRoot D‖≤1 := by
  let R := D.rootMap
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit _)
  have hIso := R.norm_map_iff_adjoint_comp_self.2 hR
  have hRnorm : ‖R‖≤1 := opNorm_le_bound R zero_le_one
    (fun z=>le_of_eq ((hIso z).trans (one_mul _).symm))
  have hRa : ‖R.adjoint‖≤1 := by rwa [adjoint.norm_map]
  refine ⟨opNorm_le_bound _ zero_le_one ?_,opNorm_le_bound _ zero_le_one ?_⟩
  · intro z
    change max ‖(0:X)‖ ‖R z‖≤1*‖z‖
    simp only [norm_zero,hIso z,one_mul]
    exact max_le (norm_nonneg _) le_rfl
  · intro z
    change ‖R.adjoint z.2‖≤1*‖z‖
    rw [one_mul]
    exact ((R.adjoint.le_opNorm z.2).trans
      (mul_le_of_le_one_left (norm_nonneg _) hRa)).trans (norm_snd_le z)

theorem native_contract (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) :
    Continuous (chosen D E) ∧ ∀ r,‖chosen D E r‖≤1 := by
  have he' : ∀ y,E y=V0808ClosedNativeChart.slice D.C t y := he
  obtain ⟨_,hEi,hInv,_⟩ := V0808DirectFourthNativeGeometry.chart D.C ht E he'
  have hD : Continuous (fun r : X×D.Erased=>fderiv ℝ E.symm (r.1,r.2)) :=
    hEi.continuous_fderiv (by norm_num)
  have hR₀ : Continuous (fun _ : X×D.Erased=>readRoot D) := continuous_const
  have hI₀ : Continuous (fun _ : X×D.Erased=>injectRoot D) := continuous_const
  have hC : Continuous (chosen D E) := by
    unfold chosen
    exact ((hR₀.clm_comp hD).clm_comp hI₀).const_smul (sampleLength (1/16) D.g₁ D.g₂)
  refine ⟨hC,?_⟩
  intro r
  have hInv₀ : ‖fderiv ℝ E.symm (r.1,r.2)‖≤10 := by
    simpa only [Equiv.apply_symm_apply] using hInv (E.symm (r.1,r.2))
  obtain ⟨hi,ho⟩ := root_contracts D
  obtain ⟨hs,hs'⟩ := sampleLength_small D.g₁ D.g₂
  have hC₀ : ‖(readRoot D).comp (fderiv ℝ E.symm (r.1,r.2))‖≤10 :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ho).trans hInv₀)
  have hC₁ : ‖((readRoot D).comp (fderiv ℝ E.symm (r.1,r.2))).comp (injectRoot D)‖≤10 :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hi).trans hC₀)
  unfold chosen
  rw [norm_smul,Real.norm_of_nonneg hs]
  exact (mul_le_mul hs' hC₁ (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem native_read (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) :
    ∃ e : X→X≃X, (∀ x z,e x z=B D.C.frame t x z) ∧
      (∀ r : X×D.Erased,
        chosen D E r=sampleLength (1/16) D.g₁ D.g₂ • fderiv ℝ (e r.1).symm (D.rootMap.adjoint r.2)) := by
  obtain ⟨e,_,_,_,hB,_,_,_,hOn,_,hEi⟩ := V0808InitialPositionSelectedChart.actual D.C ht D.root E he
  let R := D.rootMap
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit _)
  have hRI (z : X) : R.adjoint (R z)=z := congrArg (fun P : Op=>P z) hR
  have hE : E=rowEquiv R hR e := Equiv.ext hOn
  have hRead (z : D.Ambient) : readRoot D (E.symm z)=(e z.1).symm (R.adjoint z.2) := by
    rw [hE]
    exact read_replaceRow R hR (fun x z=>(e x).symm z) z
  refine ⟨e,hB,?_⟩
  intro r
  let w := R.adjoint r.2
  let T : X→D.Ambient := fun z=>(r.1,r.2+R (z-w))
  have hAff : T=(fun z : X=>(r.1,r.2-R w)+injectRoot D z) := by
    funext z
    apply Prod.ext
    · change r.1=r.1+0
      exact (add_zero r.1).symm
    · change r.2+R (z-w)=r.2-R w+R z
      rw [map_sub]
      abel
  have hTr : HasFDerivAt T (injectRoot D) w := by
    rw [hAff]
    exact ((injectRoot D).hasFDerivAt :
      HasFDerivAt (injectRoot D) (injectRoot D) w).const_add (r.1,r.2-R w)
  have hT : T w=(r.1,r.2) := by simp [T]
  have hFun : (fun z=>readRoot D (E.symm (T z)))=(e r.1).symm := by
    funext z
    rw [hRead]
    change (e r.1).symm (R.adjoint (r.2+R (z-w)))=(e r.1).symm z
    rw [map_add,hRI]
    change (e r.1).symm (w+(z-w))=_
    rw [show w+(z-w)=z by abel]
  have hD := (hEi.differentiable (by norm_num) (T w)).hasFDerivAt
  have hF := ((readRoot D).hasFDerivAt.comp w (hD.comp w hTr)).fderiv
  change fderiv ℝ (fun z=>readRoot D (E.symm (T z))) w =
    (readRoot D).comp ((fderiv ℝ E.symm (T w)).comp (injectRoot D)) at hF
  rw [hFun,hT] at hF
  unfold chosen
  exact congrArg (fun Q : Op=>sampleLength (1/16) D.g₁ D.g₂ • Q) hF.symm

end
end ColdStartV13.V0808MixedT4RawNativeMultiplier
#assert_standard_axioms ColdStartV13.V0808MixedT4RawNativeMultiplier.native_contract
#assert_standard_axioms ColdStartV13.V0808MixedT4RawNativeMultiplier.native_read
