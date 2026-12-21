import ColdStartV13.V0808GainGridNativePiola
import ColdStartV13.GainFieldLipschitz
import ColdStartV13.ClockJacobi
import ColdStartV13.GaussianObservationTwo

/-! The first derivative of the exact two-gain conditional log defining
the native material mark. No second/third chart or Hessian bounds
are used, and no reference likelihood is replaced. -/
namespace ColdStartV13.V0808GainGridPairLog
open Set Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.V0808GainGridNativePiola.Piola
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianConvolution ColdStartV13.GaussianObservation
open ColdStartV13.GaussianObservationTwo ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open private pos_normalizer from ColdStartV13.GaussianObservation
open scoped ContDiff NNReal
noncomputable section
section Log
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
def chartLog (p q : E → ℝ) (Θ : E ≃ᵐ E) (D : E → E →L[ℝ] E) (a : E) : ℝ :=
  log (p a / (q (Θ a) * (D a).det))
end Log

section Pair
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "A" => (E×E)
local notation "Tape" => (E×E)
local notation "P" => (E×(E×E))
local notation "Joint" => (E×(E×E))
def gaussianPDF' (z : E) : ℝ := prefactor E 1 * weight 1 0 z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussianPDF'_pos (z : E) : 0 < gaussianPDF' z := by
  unfold gaussianPDF' prefactor weight
  positivity

def forceWeight (μ : Measure E) (x : E) (r g s : ℝ) (z : E) : ℝ :=
  (prefactor E (r*s)*normalizer μ (r*s) (shiftedCenter x r g z)) /
    (prefactor E r * normalizer μ r x)

omit [FiniteDimensional ℝ E] in
private theorem forceWeight_pos (μ : Measure E) [IsProbabilityMeasure μ] (x : E)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (g : ℝ) (z : E) :
    0 < forceWeight μ x r g s z := by
  have h₁ := pos_normalizer μ (r*s) (shiftedCenter x r g z)
  have h₂ := pos_normalizer μ r x
  unfold forceWeight prefactor
  positivity

def gaussianPairPDF (z : E×E) : ℝ := gaussianPDF' z.1* gaussianPDF' z.2

def pairForceWeight (μ : Measure E) (x : E) (r g₁ g₂ : ℝ) (z : E×E) : ℝ :=
  forceWeight μ x r (gainNorm g₁ g₂) (noiseScale g₁ g₂) (backProjection g₁ g₂ z)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem smoothed_eq (μ : Measure E) (t : ℝ) (u : E) :
    smoothedPotential μ t u = -log (prefactor E t * normalizer μ t u) := by
  unfold smoothedPotential prefactor normalizer weight
  simp_rw [norm_sub_rev u]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem log_prior (u : E) :
    log (gaussianPDF' u) = log (prefactor E 1) - ‖u‖^2/2 := by
  have hpos : 0 < prefactor E 1 := by unfold prefactor; positivity
  unfold gaussianPDF' weight
  rw [Real.log_mul hpos.ne' (exp_pos _).ne',Real.log_exp]
  simp only [sub_zero,one_pow,mul_one]
  ring
omit [FiniteDimensional ℝ E] in
theorem pair_chartLog_energy (μ : Measure E) [IsProbabilityMeasure μ] (x : E) {r : ℝ}
    (g₁ g₂ : ℝ) (hr : 0<r) (hs : 0<noiseScale g₁ g₂) (θ : A≃ᵐA) (D : A→A→L[ℝ]A)
    (hD : ∀ u,0<(D u).det) (z : A) :
    chartLog gaussianPairPDF (fun y => gaussianPairPDF y*pairForceWeight μ x r g₁ g₂ y) θ D z =
      (1/2:ℝ)*(‖(θ z).1‖^2+‖(θ z).2‖^2-‖z.1‖^2-‖z.2‖^2) +
      smoothedPotential μ (r*noiseScale g₁ g₂) (x+r • (g₁ • (θ z).1+g₂ • (θ z).2)) -
      smoothedPotential μ r x-log (D z).det := by
  let s := noiseScale g₁ g₂
  have hpos (u : A) : 0<gaussianPairPDF u := mul_pos (gaussianPDF'_pos _) (gaussianPDF'_pos _)
  have hw : 0<pairForceWeight μ x r g₁ g₂ (θ z) := forceWeight_pos μ x hr hs _ _
  have hc (t : ℝ) (ht : 0<t) (y : E) : 0<prefactor E t*normalizer μ t y :=
    mul_pos (by unfold prefactor;positivity) (pos_normalizer μ t y)
  unfold chartLog
  rw [log_div (hpos z).ne' (mul_ne_zero (mul_ne_zero (hpos _).ne' hw.ne') (hD z).ne'),
    log_mul (mul_ne_zero (hpos _).ne' hw.ne') (hD z).ne',log_mul (hpos _).ne' hw.ne']
  simp only [gaussianPairPDF,log_mul (gaussianPDF'_pos _).ne' (gaussianPDF'_pos _).ne',log_prior,
    pairForceWeight,forceWeight,backProjection_center,
    log_div (hc _ (mul_pos hr hs) _).ne' (hc _ hr _).ne',smoothed_eq]
  ring


private local instance : NormedAddCommGroup (Tape→L[ℝ]Tape) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Tape→L[ℝ]Tape) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Joint→L[ℝ](Tape→L[ℝ]Tape)) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Joint→L[ℝ](Tape→L[ℝ]Tape)) := ContinuousLinearMap.toNormedSpace
/-- Directional center-and-pair score, with the two Gaussian rows kept
separate instead of using a fictitious Euclidean norm on the max product. -/
theorem pair_direction {F : E→ℝ} (hF : ContDiff ℝ 1 F) {L : NNReal} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun u => exp (-F u)) (volume : Measure E))
    {r : ℝ} (g₁ g₂ : ℝ) (hr : 0<r) (hs : 0<noiseScale g₁ g₂)
    (θ : E→Tape≃ᵐTape) (D : Joint→Tape→L[ℝ]Tape) (hD : ∀ p, 0<(D p).det)
    (z : Joint) (dθ : Joint→L[ℝ]Tape) (hθ : HasFDerivAt (fun p : Joint=>θ p.1 p.2) dθ z)
    (dD : Joint→L[ℝ](Tape→L[ℝ]Tape)) (hd : HasFDerivAt D dD z)
    (U : Tape ≃L[ℝ] Tape) (hU : D z = (U : Tape→L[ℝ]Tape)) (v : Joint) :
    let μ := gibbs F
    let T := θ z.1 z.2
    let Q := meanForce μ F (r*noiseScale g₁ g₂) (z.1+r • (g₁ • T.1+g₂ • T.2))
    let Q₀ := meanForce μ F r z.1
    let j := fun p : Joint => chartLog gaussianPairPDF
      (fun y=>gaussianPairPDF y*pairForceWeight μ p.1 r g₁ g₂ y) (θ p.1) (fun a=>D (p.1,a)) p.2
    fderiv ℝ j z v = inner ℝ (Q-Q₀) v.1 +
      inner ℝ (T.1+(r*g₁) • Q) (dθ v).1 + inner ℝ (T.2+(r*g₂) • Q) (dθ v).2 -
      inner ℝ z.2.1 v.2.1-inner ℝ z.2.2 v.2.2-
      LinearMap.trace ℝ Tape (((U.symm : Tape→L[ℝ]Tape).comp (dD v)).toLinearMap) := by
  intro μ T Q Q₀ j
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let ψ := fun p : Joint => θ p.1 p.2
  let W := smoothedPotential μ (r*noiseScale g₁ g₂)
  let W₀ := smoothedPotential μ r
  let y := z.1+r • (g₁ • T.1+g₂ • T.2)
  let X := ContinuousLinearMap.fst ℝ E Tape
  let S := ContinuousLinearMap.snd ℝ E Tape
  let I := ContinuousLinearMap.fst ℝ E E
  let J := ContinuousLinearMap.snd ℝ E E
  let C := X+r • (g₁ • (I.comp dθ) + g₂ • (J.comp dθ))
  have hc : HasFDerivAt (fun p : Joint => p.1+r • (g₁ • (ψ p).1+g₂ • (ψ p).2)) C z :=
    X.hasFDerivAt.add (((hθ.fst.const_smul g₁).add (hθ.snd.const_smul g₂)).const_smul r)
  have hw := (smoothedPotential_contDiff μ (mul_pos hr hs)).differentiable (by norm_num : (2:ℕ∞ω) ≠ 0)
  have hw₀ := (smoothedPotential_contDiff μ hr).differentiable (by norm_num : (2:ℕ∞ω) ≠ 0)
  have hW := (hw y).hasFDerivAt.comp z hc
  have hW₀ := (hw₀ z.1).hasFDerivAt.comp z X.hasFDerivAt
  have hpost : Q=gradient W y := meanForce_eq_gradient_smoothed hF hL hZ (mul_pos hr hs) y
  have hpre : Q₀=gradient W₀ z.1 := meanForce_eq_gradient_smoothed hF hL hZ hr z.1
  let logD := fun p => log (D p).det
  have hlog : DifferentiableAt ℝ logD z := by
    change DifferentiableAt ℝ (Real.log ∘ (fun B : Tape→L[ℝ]Tape => B.det) ∘ D) z
    exact (Real.differentiableAt_log (hD z).ne').comp z ((ClockJacobi.det_differentiable _).comp z hd.differentiableAt)
  have h₁ := (((hθ.fst.norm_sq.add hθ.snd.norm_sq).sub (S.hasFDerivAt.fst.norm_sq)).sub S.hasFDerivAt.snd.norm_sq).const_smul (1/2:ℝ)
  have hfull := (((h₁.add hW).sub hW₀).sub hlog.hasFDerivAt).fderiv
  have he : j=fun p : Joint => (1/2:ℝ)*(‖(ψ p).1‖^2+‖(ψ p).2‖^2-‖p.2.1‖^2-‖p.2.2‖^2)+
      W (p.1+r • (g₁ • (ψ p).1+g₂ • (ψ p).2))-W₀ p.1-logD p :=
    funext (fun p=>pair_chartLog_energy μ p.1 g₁ g₂ hr hs (θ p.1) _ (fun a=>hD (p.1,a)) p.2)
  rw [he]
  change fderiv ℝ _ z v = _
  rw [show fderiv ℝ (fun p : Joint =>
      (1/2:ℝ)*(‖(ψ p).1‖^2+‖(ψ p).2‖^2-‖p.2.1‖^2-‖p.2.2‖^2)+
      W (p.1+r • (g₁ • (ψ p).1+g₂ • (ψ p).2))-W₀ p.1-logD p) z = _ from hfull]
  have htr := ClockJacobi.logDet_fderiv_apply hd U hU (hD z) v
  change fderiv ℝ logD z v = _ at htr
  have hW' (u : E) : fderiv ℝ W y u = inner ℝ (gradient W y) u := inner_gradient_left.symm
  have hW₀' (u : E) : fderiv ℝ W₀ z.1 u = inner ℝ (gradient W₀ z.1) u := inner_gradient_left.symm
  simp only [sub_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
    smul_eq_mul,two_smul]
  change (1/2:ℝ)*((inner ℝ T.1 (dθ v).1+inner ℝ T.1 (dθ v).1)+(inner ℝ T.2 (dθ v).2+inner ℝ T.2 (dθ v).2)-
      (inner ℝ z.2.1 v.2.1+inner ℝ z.2.1 v.2.1)-(inner ℝ z.2.2 v.2.2+inner ℝ z.2.2 v.2.2))+
      fderiv ℝ W y (v.1+r • (g₁ • (dθ v).1+g₂ • (dθ v).2))-fderiv ℝ W₀ z.1 v.1-fderiv ℝ logD z v = _
  rw [htr,hpost,hpre,hW',hW₀']
  simp only [inner_sub_left,inner_add_left,inner_add_right,real_inner_smul_right,real_inner_smul_left]
  ring

end Pair

section Divergence
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
def divCorrection (ψ : X×F→F) (p v : X×F) :=
  LinearMap.trace ℝ F (fderiv ℝ (fun a=> (lift ψ (p.1,a) v).2-v.2) p.2).toLinearMap
theorem row_divergence (ψ : X×F→F) (hψ : ContDiff ℝ 2 ψ)
    (hp : ∀ z, (jac ψ z).det≠0) (z v : X×F) :
    divCorrection ψ z v =
      -LinearMap.trace ℝ F (((Ring.inverse (jac ψ z)).comp (fderiv ℝ (jac ψ) z (lift ψ z v))).toLinearMap) := by
  unfold divCorrection
  rw [fderiv_sub_const,divergence_lift ψ hψ hp]
  exact (LinearMap.trace ℝ F).map_neg _
def unitJac (A : F→L[ℝ]F) (hp : 0<A.det) : F ≃L[ℝ] F :=
  (A.toLinearMap.equivOfDetNeZero hp.ne').toContinuousLinearEquiv
theorem unitJac_inverse (A : F→L[ℝ]F) (hp : 0<A.det) : Ring.inverse A=((unitJac A hp).symm : F→L[ℝ]F) := by
  let B := unitJac A hp
  let e : (F→L[ℝ]F)ˣ := ⟨B,B.symm,by apply ContinuousLinearMap.ext;intro x;exact B.apply_symm_apply x,
    by apply ContinuousLinearMap.ext;intro x;exact B.symm_apply_apply x⟩
  have he : (↑e : F→L[ℝ]F)=A := rfl
  calc Ring.inverse A=Ring.inverse (e : F→L[ℝ]F) := congrArg Ring.inverse he.symm
       _ = _ := Ring.inverse_unit e

end Divergence

section Direction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- Fresh Eq. (lag), pair tape, in an arbitrary output direction v:
the adjoint subtracted from the preadjoint vector is the Gaussian
multiplication term minus the actual tape divergence, not an extra premise. -/
theorem pair_lag {F : E→ℝ} (hF : ContDiff ℝ 1 F) {L : NNReal} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a=>exp (-F a)) (volume : Measure E)) {r : ℝ} (g₁ g₂ : ℝ)
    (hr : 0<r) (hs : 0<noiseScale g₁ g₂) (θ : E→(E×E)≃ᵐ(E×E))
    (hψ : ContDiff ℝ 2 (fun z : (E×(E×E))=>θ z.1 z.2))
    (hpos : ∀ z,0<(jac (fun p : (E×(E×E))=>θ p.1 p.2) z).det) (z v : (E×(E×E))) :
    let μ := gibbs F
    let ψ := fun z : (E×(E×E))=>θ z.1 z.2
    let J := jac ψ
    let j := fun p : (E×(E×E))=>chartLog gaussianPairPDF (fun y=>gaussianPairPDF y*pairForceWeight μ p.1 r g₁ g₂ y) (θ p.1) (fun u=>J (p.1,u)) p.2
    let Y := ψ z
    let Q := meanForce μ F (r*noiseScale g₁ g₂) (z.1+r • (g₁ • Y.1+g₂ • Y.2))
    let Q₀ := meanForce μ F r z.1
    let w := lift ψ z v
    fderiv ℝ j z w = inner ℝ (Q-Q₀) v.1 + inner ℝ (Y.1-z.2.1+(r*g₁) • Q) v.2.1+inner ℝ (Y.2-z.2.2+(r*g₂) • Q) v.2.2 -
      (inner ℝ z.2.1 (w.2.1-v.2.1)+inner ℝ z.2.2 (w.2.2-v.2.2) - divCorrection ψ z v) := by
  intro μ ψ J j Y Q Q₀ w
  let e := unitJac (J z) (hpos z)
  have hj : Differentiable ℝ J := (hψ.fderiv_right (m:=1) (by norm_num)).differentiable_one.clm_comp
    (differentiable_const (c:=ContinuousLinearMap.inr ℝ E (E×E)))
  have h := pair_direction hF hL hZ g₁ g₂ hr hs θ J hpos z _
    (hψ.differentiable (by norm_num : (2:ℕ∞ω)≠0) z).hasFDerivAt _ (hj z).hasFDerivAt e rfl w
  change fderiv ℝ j z w = inner ℝ (Q-Q₀) w.1+inner ℝ (Y.1+(r*g₁) • Q) ((fderiv ℝ ψ z) w).1+inner ℝ (Y.2+(r*g₂) • Q) ((fderiv ℝ ψ z) w).2-inner ℝ z.2.1 w.2.1-inner ℝ z.2.2 w.2.2-
    LinearMap.trace ℝ (E×E) (((e.symm : (E×E)→L[ℝ](E×E)).comp (fderiv ℝ J z w)).toLinearMap) at h
  have hwp : w.1=v.1 := rfl
  have hl : fderiv ℝ ψ z w=v.2 := lift_right ψ z v (hpos z).ne'
  rw [hwp,hl,←unitJac_inverse (J z) (hpos z)] at h
  have htr := row_divergence ψ hψ (fun y=>(hpos y).ne') z v
  rw [htr,h]
  simp only [inner_sub_left,inner_add_left,inner_sub_right]
  ring
end Direction

open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitFreshLocalRows (pairWeights Times)
open ColdStartV13.VisitStackAuxiliaryWeightedN (fittedRows)
open ColdStartV13.VisitScheduledPhysicalScore (physicalN)
open ColdStartV13.GaussianSobolev (basisDir)
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Y" => X×B

def pairLog (μ : Measure X) (r g₁ g₂ : ℝ) (θ : X→B≃ᵐB) (y : Y) :=
  chartLog gaussianPairPDF (fun x=>gaussianPairPDF x*pairForceWeight μ y.1 r g₁ g₂ x)
    (θ y.1) (fderiv ℝ (θ y.1)) y.2

def pairMark (μ : Measure X) (r g₁ g₂ : ℝ) (θ : X→B≃ᵐB) (y : Y)
    (p : B→L[ℝ]ℝ) : Y→L[ℝ]ℝ :=
  let L := liftMap (fun v : Y=>θ v.1 v.2) y
  let S := ContinuousLinearMap.snd ℝ X B
  (fderiv ℝ (pairLog μ r g₁ g₂ θ) y).comp L+p.comp (S.comp L-S)

/-- The original selected row, with the Gaussian adjoint trace and the
nonzero rank-one correction both read from the exact fitted inverse. -/
theorem actual (C : Data d) {r g₁ g₂ : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : g₁^2+g₂^2<1)
    (tm : Times) (θ : X→B≃ᵐB) (hθ : ∀ x y,θ x y=y+correction C.frame hr hr1 tm x y)
    (a : Y) (k : Option Bool×Fin d) (p : B→L[ℝ]ℝ) :
    let U := scaledPotential C.U C.a
    let μ := gibbs U
    let T := θ a.1 a.2
    let F := physicalN none r (fittedRows C.frame hr hr1 0 (pairWeights C.p r C.q C.L tm))
    let J := V0808GainGridPairGaussian.tape F k r a.1
    let v := V0808GainGridNativePiola.direction r (basisDir k)
    let Q := meanForce μ U (r*noiseScale g₁ g₂) (a.1+r • (g₁ • T.1+g₂ • T.2))
    let Q₀ := meanForce μ U r a.1
    pairMark μ r g₁ g₂ θ a p v=
      inner ℝ (Q-Q₀) v.1+inner ℝ (T.1-a.2.1+(r*g₁) • Q) v.2.1+
        inner ℝ (T.2-a.2.2+(r*g₂) • Q) v.2.2-
      (inner ℝ a.2.1 (J a.2).1+inner ℝ a.2.2 (J a.2).2-
        LinearMap.trace ℝ B (fderiv ℝ J a.2).toLinearMap)+p (J a.2) := by
  intro U μ T F J v Q Q₀
  have ha : 0<C.a := C.pars.1
  let S := sqrt C.a • ContinuousLinearMap.id ℝ X
  have hW : ContDiff ℝ 1 U := C.hU.comp S.contDiff
  have hWL := GainFieldLipschitz.lipschitz_scaled_gradient (C.hU.differentiable one_ne_zero) C.hlip (NNReal.mk _ ha.le)
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  let ψ := fun z : Y=>θ z.1 z.2
  obtain ⟨hd,hpos⟩ := V0808GainGridNativePiola.geometry C hr hr1 tm θ hθ
  have hn : 0<noiseScale g₁ g₂ := Real.sqrt_pos.mpr (by
    unfold gainNorm
    rw [Real.sq_sqrt (by positivity)]
    exact sub_pos.mpr hg)
  have H := pair_lag hW hWL hZ g₁ g₂ hr hn
    θ (hd.of_le (by simp)) hpos a v
  have he : (fun b : Y => chartLog gaussianPairPDF
      (fun x=>gaussianPairPDF x*pairForceWeight μ b.1 r g₁ g₂ x) (θ b.1)
      (fun c=>jac ψ (b.1,c)) b.2)=pairLog μ r g₁ g₂ θ := by
    funext b
    have e : (fun c=>jac ψ (b.1,c))=fderiv ℝ (θ b.1) := by
      funext c
      exact jac_eq_fibre ψ (hd.differentiable (by simp)) (b.1,c)
    change chartLog _ _ _ (fun c=>jac ψ (b.1,c)) _=chartLog _ _ _ (fderiv ℝ (θ b.1)) _
    rw [e]
  change fderiv ℝ _ a (lift ψ a v) = _ at H
  rw [he] at H
  have ht : J=(fun b=>(lift ψ (a.1,b) v).2-v.2) :=
    funext (V0808GainGridNativePiola.tape C hr hr1 tm θ hθ k a.1)
  have hm : pairMark μ r g₁ g₂ θ a p v =
      fderiv ℝ (pairLog μ r g₁ g₂ θ) a (lift ψ a v)+p ((lift ψ a v).2-v.2) := rfl
  rw [hm,H,ht,divCorrection]
  rfl

end
end ColdStartV13.V0808GainGridPairLog
