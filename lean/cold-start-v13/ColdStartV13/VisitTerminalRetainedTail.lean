import ColdStartV13.VisitTerminalNativeTail
import ColdStartV13.VisitPositionFixedStackCotangent
import ColdStartV13.VisitNativeArrayAffineScore
import ColdStartV13.VisitGainColumnPhysicalSplit

namespace ColdStartV13.VisitTerminalRetainedTail

open MeasureTheory Finset Real Set
open scoped ENNReal
noncomputable section

variable {Ω X A : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

def energy (μ : Measure Ω) (f : Ω→X) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (‖f ω‖^2) ∂μ

theorem sq_add (x y : X) : ‖x+y‖^2≤2*‖x‖^2+2*‖y‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans (by
    nlinarith [sq_nonneg (‖x‖-‖y‖)])

theorem add_energy (μ : Measure Ω) (u v : Ω→X)
    (hu : AEMeasurable (fun ω=>‖u ω‖^2) μ) (hv : AEMeasurable (fun ω=>‖v ω‖^2) μ) :
    energy μ (fun ω=>u ω+v ω)≤2*energy μ u+2*energy μ v := by
  unfold energy
  calc
    _ ≤ ∫⁻ ω, (2*ENNReal.ofReal (‖u ω‖^2)+2*ENNReal.ofReal (‖v ω‖^2)) ∂μ :=
      lintegral_mono fun ω=>by
        have htwo : ENNReal.ofReal (2:ℝ)=2 := by norm_num
        rw [←htwo,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
          ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
          ←ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (sq_add (u ω) (v ω))
    _ = _ := by
      have hF : AEMeasurable (fun ω=>2*ENNReal.ofReal (‖u ω‖^2)) μ :=
        aemeasurable_const.mul hu.ennreal_ofReal
      rw [lintegral_add_left' hF,lintegral_const_mul'' _ hu.ennreal_ofReal,
        lintegral_const_mul'' _ hv.ennreal_ofReal]

/-- The first mixed term in section 6.3 reads the unscaled angular
correction and the scaled covector with their correct two different
linear maps. The native scaled map contributes B∘L, not B∘L⁻¹. -/
theorem angular_first [NormedSpace ℝ X] (L L' : A→L[ℝ]A) (A₀ B₀ : A→L[ℝ]X) (ω h : A) {a b : ℝ}
    (hr : L (L' h)=h) (ha : ‖A₀‖≤a) (hb : ‖B₀.comp L‖≤b) :
    ‖A₀ ω+B₀ h‖^2≤2*(a^2*‖ω‖^2+b^2*‖L' h‖^2) := by
  have hA : ‖A₀ ω‖≤a*‖ω‖ :=
    (A₀.le_opNorm ω).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hB : ‖B₀ h‖≤b*‖L' h‖ := by
    calc
      ‖B₀ h‖ = ‖(B₀.comp L) (L' h)‖ := congrArg (fun y=>‖B₀ y‖) hr.symm
      _ ≤ b*‖L' h‖ := ((B₀.comp L).le_opNorm (L' h)).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hA₂ := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hB₂ := pow_le_pow_left₀ (norm_nonneg _) hB 2
  rw [mul_pow] at hA₂ hB₂
  linarith [sq_add (A₀ ω) (B₀ h)]


/-- A pointwise two-charge squared norm bound passes to a true joint
expectation without replacing either component or asking for product
independence. -/
theorem charge_two {Y V : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup V]
    (μ : Measure Ω) (f : Ω→X) (g : Ω→Y) (h : Ω→V) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hg : AEMeasurable (fun ω=>‖g ω‖^2) μ)
    (hh : AEMeasurable (fun ω=>‖h ω‖^2) μ)
    (H : ∀ᵐ ω ∂μ, ‖f ω‖^2≤a*‖g ω‖^2+b*‖h ω‖^2) :
    energy μ f≤ENNReal.ofReal a*energy μ g+ENNReal.ofReal b*energy μ h := by
  unfold energy
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal a*ENNReal.ofReal (‖g ω‖^2)+
        ENNReal.ofReal b*ENNReal.ofReal (‖h ω‖^2) ∂μ :=
      lintegral_mono_ae <| H.mono fun ω hω=>by
        rw [←ENNReal.ofReal_mul ha,←ENNReal.ofReal_mul hb,
          ←ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hω
    _ = _ := by
      have hF : AEMeasurable (fun ω=>ENNReal.ofReal a*ENNReal.ofReal (‖g ω‖^2)) μ :=
        aemeasurable_const.mul hg.ennreal_ofReal
      rw [lintegral_add_left' hF,lintegral_const_mul'' _ hg.ennreal_ofReal,
        lintegral_const_mul'' _ hh.ennreal_ofReal]

theorem corrected_position (μ : Measure Ω) (U u : Ω→X)
    (hu : AEMeasurable (fun ω=>‖u ω‖^2) μ)
    (hΔ : AEMeasurable (fun ω=>‖U ω-u ω‖^2) μ) :
    energy μ U≤2*energy μ u+2*energy μ (fun ω=>U ω-u ω) := by
  have h := add_energy μ u (fun ω=>U ω-u ω) hu hΔ
  have he : (fun ω=>u ω+(U ω-u ω))=U := by
    funext ω
    abel
  rwa [he] at h

/-- Positive summands are priced in ENNReal first. In particular the
Bochner tail is not inferred from its definition with a junk value. -/
theorem realize (μ : Measure Ω) (g : Ω→ℝ) (hg : AEStronglyMeasurable g μ)
    (hg₀ : ∀ ω,0≤g ω) {b : ℝ}
    (hb : (∫⁻ω,ENNReal.ofReal (g ω) ∂μ)≤ENNReal.ofReal b) (hb₀ : 0≤b) :
    Integrable g μ ∧ (∫ ω,g ω ∂μ)≤b := by
  have h₀ := ae_of_all μ hg₀
  have hI := (lintegral_ofReal_ne_top_iff_integrable hg h₀).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  refine ⟨hI,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h₀ hg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hb₀)

/-- Every contribution is nonnegative. Retain exactly the native
Gaussian origin input, corrected phase price, angular weighted test,
raw position score and momentum price, and selected curvature term.
Š is a stack price, not an extra hypothesis on the incoming law. -/
theorem amounts {I K O P Z W DU F G dP dZ dW dU dF dG dH : ℝ≥0∞}
    (hP : P≤2*O+4*dP*K) (hZ : Z≤dZ*K) (hW : W≤dW*K)
    (hDU : DU≤dU*P) (hF : F≤dF*(P+W))
    (hG : G≤2*I+2*DU+dG*Z+dH*W) :
    F≤(dF*(2*O+4*dP+dW))*(1+I+K) ∧
    G≤(2+2*dU*(2*O+4*dP)+dG*dZ+dH*dW)*(1+I+K) := by
  let s := 1+I+K
  have h1 : 1≤s := by dsimp only [s]; exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
  have hI : I≤s := by dsimp only [s]; exact (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)
  have hK : K≤s := by dsimp only [s]; exact le_add_of_nonneg_left zero_le
  have hP' : P≤(2*O+4*dP)*s := by
    apply hP.trans
    calc
      2*O+4*dP*K = 2*O*1+4*dP*K := by ring
      _ ≤ 2*O*s+4*dP*s := by gcongr
      _ = (2*O+4*dP)*s := by ring
  have hZ' : Z≤dZ*s := hZ.trans (by gcongr)
  have hW' : W≤dW*s := hW.trans (by gcongr)
  constructor
  · exact hF.trans ((show dF*(P+W)≤dF*((2*O+4*dP)*s+dW*s) by gcongr).trans_eq (by ring))
  · apply hG.trans
    have hDU' : DU≤dU*((2*O+4*dP)*s) := hDU.trans (by gcongr)
    exact (show 2*I+2*DU+dG*Z+dH*W≤2*s+2*(dU*((2*O+4*dP)*s))+dG*(dZ*s)+dH*(dW*s) by
      gcongr).trans_eq (by ring)

/-- The real form of the terminal comparison needs a literal unshifted
(1+I+K). This conversion is only used after the nonnegative upstream
budgets have been proved on the actual law. -/
theorem terminal_real (μ : Measure Ω) (F G : Ω→ℝ)
    (hFm : AEStronglyMeasurable F μ) (hGm : AEStronglyMeasurable G μ)
    (hF₀ : ∀ ω,0≤F ω) (hG₀ : ∀ ω,0≤G ω)
    {I K bF bG : ℝ} (hI : 0≤I) (hK : 0≤K) (hbF : 0≤bF) (hbG : 0≤bG)
    (hF : (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ)≤ENNReal.ofReal bF*(1+ENNReal.ofReal I+ENNReal.ofReal K))
    (hG : (∫⁻ ω, ENNReal.ofReal (G ω) ∂μ)≤ENNReal.ofReal bG*(1+ENNReal.ofReal I+ENNReal.ofReal K)) :
    Integrable F μ ∧ Integrable G μ ∧
      (∫ ω,F ω ∂μ)≤bF*(1+I+K) ∧ (∫ ω,G ω ∂μ)≤bG*(1+I+K) := by
  have hs : 0≤1+I+K := by positivity
  have h (b : ℝ) (hb : 0≤b) :
      ENNReal.ofReal b*(1+ENNReal.ofReal I+ENNReal.ofReal K)=ENNReal.ofReal (b*(1+I+K)) := by
    rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add (by norm_num) hI,
      ←ENNReal.ofReal_add (by positivity) hK, ←ENNReal.ofReal_mul hb]
  obtain ⟨hFI,hFB⟩ := realize μ F hFm hF₀ (hF.trans_eq (h bF hbF)) (mul_nonneg hbF hs)
  obtain ⟨hGI,hGB⟩ := realize μ G hGm hG₀ (hG.trans_eq (h bG hbG)) (mul_nonneg hbG hs)
  exact ⟨hFI,hGI,hFB,hGB⟩

end
end ColdStartV13.VisitTerminalRetainedTail

#print axioms ColdStartV13.VisitTerminalRetainedTail.add_energy
#print axioms ColdStartV13.VisitTerminalRetainedTail.angular_first
#print axioms ColdStartV13.VisitTerminalRetainedTail.amounts
#print axioms ColdStartV13.VisitTerminalRetainedTail.terminal_real


namespace ColdStartV13.VisitTerminalRetainedExact

open MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitGainColumnPhysicalSplit ColdStartV13.VisitNativeArrayBilinear
open ColdStartV13.VisitNativeArrayAffineScore ColdStartV13.VisitPositionFixedStackChart
open ColdStartV13.VisitTerminalRetainedTail ColdStartV13.VisitGramGeometry
noncomputable section

/-- No replacement for the phase covector: read the actual G minus the
observed column times the raw momentum score, then scale by the
literal radii. This is §6.3's first angular multiplier. -/
theorem actual_F1 {d n : ℕ}
    (C : State d (n+1)≃State d (n+1)) (k : Joint (Space d)→ℝ)
    (L : State d (n+1)→ℝ) (b v : Fin (n+1)→ℝ) (η dotη : Fin n→ℝ)
    (Scale Undo : ArraySpace (n+1) d→L[ℝ]ArraySpace (n+1) d)
    (hScale : ∀ y,Scale (Undo y)=y)
    {a₀ b₀ : ℝ} (ha : ‖(lift (d:=d) (nonspare η)).adjoint‖≤a₀)
    (hb : ‖(lift (d:=d) (nonspare dotη)).adjoint.comp Scale‖≤b₀)
    (x : State d (n+1)) :
    let ω := VisitActualAngularMixed.correction k b v C x
    let h := G L x-lift b (VisitActualAngularMixed.Z k b C x)
    let F₁ := (lift (nonspare η)).adjoint ω+(lift (nonspare dotη)).adjoint h
    ‖F₁‖^2≤2*(a₀^2*‖ω‖^2+b₀^2*‖Undo h‖^2) := by
  intro ω h F₁
  exact angular_first Scale Undo (lift (nonspare η)).adjoint (lift (nonspare dotη)).adjoint
    ω h (hScale h) ha hb

/-- The inverse derivative used in the native pair code really is
the inverse Jacobian on the fixed observed-array fibre. -/
theorem pull_eq_slice {d n : ℕ} (C : State d n≃State d n) (hp : ∀ y,(C y).1=y.1)
    (he : ContDiff ℝ 1 C) (hi : ContDiff ℝ 1 C.symm) (x : Space d) (y : ArraySpace n d) :
    pull C (x,y)=(arrayJacobian C hp he hi x (input C x y)).symm.toContinuousLinearMap := by
  rw [(arrayJacobian_original C hp he hi x (input C x y)).2,output_input C hp]
  let A := ArraySpace n d
  let I := inr ℝ (Space d) A
  have hI : HasFDerivAt (fun q : A=>(x,q)) I y := by
    simpa [I] using (inr ℝ (Space d) A).hasFDerivAt.const_add (x,0)
  have hC := (hi.differentiable one_ne_zero (x,y)).hasFDerivAt.comp y hI
  have e := (snd ℝ (Space d) A).hasFDerivAt.comp y hC
  exact e.fderiv.symm

/-- Loading the unchanged initial read of the inverse cotangent
costs its operator norm, not the ambient number of rows. This consumes
the actual fixed-array derivative; it does not differentiate it again. -/
theorem load_HS {X E V ι : Type*} [Fintype ι]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis ι ℝ X) (R : E→L[ℝ]V)
    {F : X→E} {D : X→L[ℝ]E} {x : X} (hF : HasFDerivAt F D x) :
    hsSq e (fderiv ℝ (fun y=>R (F y)) x)≤‖R‖^2*hsSq e D := by
  change hsSq e (fderiv ℝ (⇑R ∘ F) x)≤‖R‖^2*hsSq e D
  rw [(R.hasFDerivAt.comp x hF).fderiv]
  unfold hsSq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => by
    rw [comp_apply,←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2

end
end ColdStartV13.VisitTerminalRetainedExact

#print axioms ColdStartV13.VisitTerminalRetainedExact.actual_F1
#print axioms ColdStartV13.VisitTerminalRetainedExact.pull_eq_slice
#print axioms ColdStartV13.VisitTerminalRetainedExact.load_HS


namespace ColdStartV13.VisitTerminalTailDyadic
open Real Set MeasureTheory
open ColdStartV13.VisitPrecisionAverage

theorem qInv_pow_le {A K s j : ℕ} (hd : K=2^s) (hA : 90≤A) (hcut : A^2≤K)
    (hj : j≤38000) :
    (Precision.q A K)⁻¹^j≤(2:ℝ)^(19*Precision.bits A K s) := by
  have hA₂ : 90^2≤A^2 := Nat.pow_le_pow_left hA _
  have hJK : 4*j≤19*K := by omega
  have hq : (Precision.q A K)⁻¹=(2:ℝ)^(s*A*4*K) := by
    unfold Precision.q Precision.n Precision.M₀
    rw [inv_inv,hd]
    push_cast
    simp only [←pow_mul]
  rw [hq,←pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  calc
    s*A*4*K*j = (s*A*K)*(4*j) := by ring
    _ ≤ (s*A*K)*(19*K) := Nat.mul_le_mul_left _ hJK
    _ = 19*Precision.bits A K s := by unfold Precision.bits; ring

theorem price_plus_one {A K s j : ℕ} (hd : K=2^s) (hA : 90≤A) (hcut : A^2≤K)
    (hj : j≤38000) (hL : 1≤Precision.bits A K s) :
    (Precision.q A K)⁻¹^j+1≤(2:ℝ)^(20*(Precision.bits A K s:ℝ)) := by
  let L := Precision.bits A K s
  have h₁ : 1≤(2:ℝ)^(19*L) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (2:ℝ)^(19*L)+(2:ℝ)^(19*L) := add_le_add (qInv_pow_le hd hA hcut hj) h₁
    _ = (2:ℝ)^(19*L+1) := by rw [pow_succ]; ring
    _ ≤ (2:ℝ)^(20*L) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [←Real.rpow_natCast]; norm_cast

/-- The exact endpoint cap used by common_multest with the original
dyadic slack. A q-polynomial far larger than any native coefficient
is still harmless against the exponentially suppressed window tail. -/
theorem bracket_tail_budget {A K s j : ℕ} (hd : K=2^s) (hA : 90≤A) (hcut : A^2≤K)
    (hj : j≤38000) (hL : 1≤Precision.bits A K s)
    (F G : ℝ→ℝ) {B : ℝ} (hB : 1≤B) :
    let L := Precision.bits A K s
    let P := endPoint L
    (∀ v∈Icc (10:ℝ) (P+6), F v≤(Precision.q A K)⁻¹^j*B ∧ G v≤(Precision.q A K)⁻¹^j*B) →
    ∀ v∈Ioc P (P+2), F v≤(2:ℝ)^(20*(L:ℝ))*B ∧
      G v+(2:ℝ)^(-4*(L:ℝ))≤(2:ℝ)^(20*(L:ℝ))*B := by
  intro L P h v hv
  have hP : 10≤P := by
    dsimp [P,endPoint]
    have h0 : (0:ℝ)≤(L:ℝ) := Nat.cast_nonneg _
    linarith
  have hv' : v∈Icc (10:ℝ) (P+6) := ⟨hP.trans hv.1.le, hv.2.trans (by linarith)⟩
  let r := (Precision.q A K)⁻¹^j
  have hR : r+1≤(2:ℝ)^(20*(L:ℝ)) := price_plus_one hd hA hcut hj hL
  have hB₀ : 0≤B := by linarith
  have hF : F v≤r*B := (h v hv').1
  have hG : G v≤r*B := (h v hv').2
  have hε : (2:ℝ)^(-4*(L:ℝ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have z : (0:ℝ)≤(L:ℝ) := Nat.cast_nonneg _
    linarith)
  refine ⟨hF.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans hR) hB₀),?_⟩
  calc
    _ ≤ r*B+1 := add_le_add hG hε
    _ ≤ (r+1)*B := by rw [add_mul,one_mul]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hR hB₀

end ColdStartV13.VisitTerminalTailDyadic
#print axioms ColdStartV13.VisitTerminalTailDyadic.qInv_pow_le
#print axioms ColdStartV13.VisitTerminalTailDyadic.price_plus_one
#print axioms ColdStartV13.VisitTerminalTailDyadic.bracket_tail_budget

