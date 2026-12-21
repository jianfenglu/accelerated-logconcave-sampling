import ColdStartV13.V0806InitialActiveTranspose
import ColdStartV13.VisitMeanForceSourceWeak
import ColdStartV13.VisitLiteralTimeVelocity
import ColdStartV13.VisitCoefficientPhysicalPath
import ColdStartV13.VisitCoefficientJointHessianPrice

/-! Native fixed-length, fixed-precision slice of the initial transpose
price. The integrand uses the actual latent recorded in the original
retained Gaussian law, not the same law redrawn at the observed array. -/
namespace ColdStartV13.V0806InitialTransposeSlice
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitFullArrayChart (rowEquiv read_replaceRow)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d
local notation "S" C:max => State d (Total (Data.p C) (Data.H C)+1)

def root (C : Data d) := (0 : Fin (Total C.p C.H)).castSucc
def port (C : Data d) : X→L[ℝ]A C := lift (basis (root C))
def factor (C : Data d) : ℝ := 5*(12*priceC C.q)^2*C.a

def cost (C : Data d) (E : S C≃S C) (ζ : Reduction C.p C.H)
    (μ : Measure X) (x : X) (s p : ℝ) {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ X) : ℝ≥0∞ :=
  let β := gain p
  let b := full β (retained C.p C.H ζ s)
  ∫⁻ y : A C, let v := port C (z μ β (normalizedRead β b y))
    let a' := (E (x,y)).2
    let K := fun x₁ : X=>(fderiv ℝ (fun a : A C=>(E.symm (x₁,a)).2) a').adjoint v
    ENNReal.ofReal (‖K x-v‖^2+hsSq e (fderiv ℝ K x)) ∂rawLaw μ β b

def charge (C : Data d) (ζ : Reduction C.p C.H)
    (μ : Measure X) (x : X) (s p : ℝ) : ℝ≥0∞ :=
  let β := gain p
  let b := full β (retained C.p C.H ζ s)
  ∫⁻y : A C, ENNReal.ofReal (V0806InitialActiveTranspose.active C x (readBlock (root C) y)
    (z μ β (normalizedRead β b y))) ∂rawLaw μ β b

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) :
    ∃ E : S C≃S C, (∀ y,E y=chartT C.frame C.p1 (port C) (t,y)) ∧
      ∀ {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ X) (ζ : Reduction C.p C.H)
        (μ : Measure X) (x : X) (s p : ℝ),
        cost C E ζ μ x s p e≤ENNReal.ofReal (factor C)*charge C ζ μ x s p := by
  let R := port C
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit (root C))
  let r : VisitNativeTraceRead.Slots (Total C.p C.H+1) 0 := .root (root C)
  let hr : r.rows.Nodup := List.nodup_singleton _
  obtain ⟨e₀,hRead,hPhys,hPrice⟩ := V0806InitialActiveTranspose.actual C (root C) ht
  let E := VisitNativeTraceReinsertion.chart r hr e₀
  obtain ⟨e₁,_,_,_,hEi,_,_,_,hRead',_,_,_⟩ := V0806InitialAmbientJets.actual (h:=0) C (root C) ht
  have hEq : e₁=e₀ := by
    apply Equiv.ext
    rintro ⟨x,z⟩
    exact (hRead' x z).trans (hRead x z).symm
  subst e₁
  have hE (y : S C) : E y=chartT C.frame C.p1 R (t,y) := hPhys y
  refine ⟨E,hE,?_⟩
  intro I iI e ζ
  let K := ENNReal.ofReal (factor C)
  have hK : 0≤factor C := by
    unfold factor
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) C.pars.1.le
  have hSlice (μ : Measure X) (x : X) (s p : ℝ) :
      cost C E ζ μ x s p e ≤ K*charge C ζ μ x s p := by
    let β := gain p
    let b := full β (retained C.p C.H ζ s)
    unfold cost charge
    rw [←lintegral_const_mul' _ _ (show K≠⊤ from ENNReal.ofReal_ne_top)]
    apply lintegral_mono
    intro y
    let v := z μ β (normalizedRead β b y)
    let a' := (E (x,y)).2
    let N := fun x₁ : X=>(fderiv ℝ (fun a : A C=>(E.symm (x₁,a)).2) a').adjoint (R v)
    let H := V0806InitialActiveTranspose.active C x (readBlock (root C) y) v
    have hRV : R.adjoint (R v)=v := DFunLike.congr_fun hR v
    have hpos : (E (x,y)).1=x := congrArg Prod.fst (hPhys (x,y))
    have hpre : E.symm (x,a')=(x,y) := by
      rw [show (x,a')=E (x,y) from Prod.ext hpos.symm rfl,Equiv.symm_apply_apply]
    have hPack := VisitTraceExtension.read_replace r.pack r.fill (VisitNativeTraceRead.pack_fill r hr)
      e₀.symm (x,a')
    change r.pack (E.symm (x,a'))=e₀.symm (r.pack (x,a')) at hPack
    rw [hpre] at hPack
    have hRoot : (e₀.symm (x,R.adjoint a')).2=readBlock (root C) y := by
      have hAdj : R.adjoint a'=readBlock (root C) a' := V0806SignedAmbientJets.adjoint_read (root C) a'
      rw [hAdj]
      exact (congrArg Prod.snd hPack).symm
    have hG : V0806SignedAmbientJets.frozenTranspose E a' (R v)=fun x₁=>N x₁-R v := by
      funext x₁
      have hd : V0806SignedAmbientJets.arrayDerivative E.symm (x₁,a')=
          fderiv ℝ (fun a : A C=>(E.symm (x₁,a)).2) a' :=
        (((snd ℝ X (A C)).hasFDerivAt.comp a'
          (((hEi.differentiable (by norm_num)) (x₁,a')).hasFDerivAt.comp a'
            (hasFDerivAt_prodMk_right (𝕜:=ℝ) x₁ a'))).fderiv).symm
      change (V0806SignedAmbientJets.arrayDerivative E.symm (x₁,a')).adjoint (R v)-R v=_
      rw [hd]
    have hL := hPrice x a' (R v) e
    dsimp only at hL
    have hH : V0806InitialActiveTranspose.active C x (e₀.symm (x,R.adjoint a')).2 (R.adjoint (R v))=H := by
      rw [hRV,hRoot]
    change ‖V0806SignedAmbientJets.frozenTranspose E a' (R v) x‖^2≤_*
        V0806InitialActiveTranspose.active C x (e₀.symm (x,R.adjoint a')).2 (R.adjoint (R v)) ∧
      hsSq e (fderiv ℝ (V0806SignedAmbientJets.frozenTranspose E a' (R v)) x)≤_*
        V0806InitialActiveTranspose.active C x (e₀.symm (x,R.adjoint a')).2 (R.adjoint (R v)) at hL
    rw [hG,fderiv_sub_const,hH] at hL
    change ENNReal.ofReal (‖N x-R v‖^2+hsSq e (fderiv ℝ N x)) ≤
      ENNReal.ofReal (factor C)*ENNReal.ofReal H
    rw [←ENNReal.ofReal_mul hK]
    apply ENNReal.ofReal_le_ofReal
    change ‖N x-R v‖^2+hsSq e (fderiv ℝ N x)≤5*(12*priceC C.q)^2*C.a*H
    exact (add_le_add hL.1 hL.2).trans_eq (by ring)
  exact hSlice

#print axioms actual
end
end ColdStartV13.V0806InitialTransposeSlice

#assert_standard_axioms ColdStartV13.V0806InitialTransposeSlice.actual
