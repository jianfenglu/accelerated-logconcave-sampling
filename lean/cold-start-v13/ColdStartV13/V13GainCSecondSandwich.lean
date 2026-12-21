import ColdStartV13.V13GainCSecondHessian
import ColdStartV13.V13GainCSecondDifferential
import ColdStartV13.V13GainCFirstAssemble
import ColdStartV13.V13GainCSecondIntegral
import ColdStartV13.V13GainCSecondMeasurable

/-! Pointwise two-cut arithmetic of the actual signed angular C₂ integrand.
No signed integral is differentiated in this module. The component
capacities are the actual H/U/J witnesses used by the source. -/
namespace ColdStartV13.V13GainCSecondSandwich

open Finset Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.V13GainCFirstTensor
open ColdStartV13.V13GainCFirstCalculus ColdStartV13.V13GainCRankFourCross
open ColdStartV13.V13GainCSecondInverseCuts ColdStartV13.V13GainCSecondDifferential
open ColdStartV13.V13GainPhysicalC ColdStartV13.V13GainCFirstSandwich
open ColdStartV13.V13GainCFirstEnvelope
open scoped ContDiff

noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private local instance : NormedAddCommGroup (Endo I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Endo I) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (DMap I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (DMap I) := ContinuousLinearMap.toNormedSpace

private theorem linearSplit_cap (A : Endo I) {a : ℝ} (ha : ‖A‖≤a) :
    splitBound (linearMatrix A) a := fun u v=>
  (linearMatrix_splitBound A u v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

private theorem coeff₂_add (F G : V I→V I→Endo I) :
    coeff₂ (fun v w=>F v w+G v w) = fun i j k l=>coeff₂ F i j k l+coeff₂ G i j k l := by
  funext i j k l
  simp only [coeff₂,add_apply,PiLp.add_apply]

set_option maxHeartbeats 1100000 in
theorem secondCuts_mul {F G : V I→Endo I} {x : V I} {ρ f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (hF : ContDiff ℝ ω F) (hG : ContDiff ℝ ω G)
    (hf₁ : 0≤f₁) (hf₂ : 0≤f₂) (hg₁ : 0≤g₁) (hg₂ : 0≤g₂)
    (hF₀ : ‖F x‖≤f₀) (hG₀ : ‖G x‖≤g₀)
    (hF₁ : firstCuts ρ F x f₁) (hG₁ : firstCuts ρ G x g₁)
    (hF₂ : secondCuts ρ F x f₂) (hG₂ : secondCuts ρ G x g₂) :
    secondCuts ρ (fun y=>F y*G y) x (f₂*g₀+2*f₁*g₁+f₀*g₂) := by
  let D := ρ • fderiv ℝ F x
  let E := ρ • fderiv ℝ G x
  let C := coeff₂ (fun v w=>D v*E w)
  have hf₀ := (norm_nonneg (F x)).trans hF₀
  have hg₀ := (norm_nonneg (G x)).trans hG₀
  have hC : twoCuts₂ C (f₁*g₁) := by
    unfold C
    exact actual_crossed_twoCuts₂ D E hf₁ hg₁ hF₁ hG₁
  have hCs : twoCuts₂ (coeff₂ (fun v w=>D w*E v)) (f₁*g₁) := twoCuts₂_swapDirections hC
  have hR : twoCuts₂ (coeff₂ (fun v w=>(ρ^2 • inverseD₂ F x v w)*G x)) (f₂*g₀) := by
    rw [coeff₂_mul_right]
    exact twoCuts₂_rightMul hg₀ hf₂ (linearSplit_cap _ hG₀) hF₂
  have hL : twoCuts₂ (coeff₂ (fun v w=>F x*(ρ^2 • inverseD₂ G x v w))) (f₀*g₂) := by
    rw [coeff₂_mul_left]
    exact twoCuts₂_leftMul hf₀ hg₂ (linearSplit_cap _ hF₀) hG₂
  have hEq (v w : V I) : ρ^2 • inverseD₂ (fun y=>F y*G y) x v w =
      (ρ^2 • inverseD₂ F x v w)*G x + D w*E v + D v*E w + F x*(ρ^2 • inverseD₂ G x v w) := by
    rw [show inverseD₂ (fun y=>F y*G y) x v w = d₂ (fun y=>F y*G y) x v w from
      (d₂_eq_iterated _ (hF.mul hG) x v w).symm, d₂_mul hF hG]
    have hFd₂ : d₂ F x v w=inverseD₂ F x v w := d₂_eq_iterated F hF x v w
    have hGd₂ : d₂ G x v w=inverseD₂ G x v w := d₂_eq_iterated G hG x v w
    rw [hFd₂,hGd₂]
    simp only [smul_add,D,E,smul_apply,d₁]
    have hs (A B : Endo I) : (ρ • A)*(ρ • B)=ρ^2 • (A*B) := calc
      _ = ρ • (A*(ρ • B)) := Algebra.smul_mul_assoc ρ A (ρ • B)
      _ = _ := by rw [Algebra.mul_smul_comm ρ A B,smul_smul,← pow_two]
    rw [Algebra.smul_mul_assoc (ρ^2) (inverseD₂ F x v w) (G x),
      Algebra.mul_smul_comm (ρ^2) (F x) (inverseD₂ G x v w),hs,hs]
  have he : coeff₂ (fun v w=>ρ^2 • inverseD₂ (fun y=>F y*G y) x v w) =
      coeff₂ (fun v w=>(ρ^2 • inverseD₂ F x v w)*G x + D w*E v + D v*E w +
        F x*(ρ^2 • inverseD₂ G x v w)) := congrArg coeff₂ (funext fun v=>funext (hEq v))
  change twoCuts₂ _ _
  rw [he,coeff₂_add,coeff₂_add,coeff₂_add]
  have h := twoCuts₂_add (twoCuts₂_add (twoCuts₂_add hR hCs) hC) hL
  simpa only [show f₂*g₀+f₁*g₁+f₁*g₁+f₀*g₂=f₂*g₀+2*f₁*g₁+f₀*g₂ by ring] using h

open ColdStartV13.V13GainCSecondIntegral ColdStartV13.V13GainCSecondMeasurable
open ColdStartV13.V13GainCFirstAssemble
open private ColdStartV13.V13GainPhysicalC.skew_norm from ColdStartV13.V13GainPhysicalC
open private ColdStartV13.V13GainPhysicalC.skewRead_norm from ColdStartV13.V13GainPhysicalC
open private ColdStartV13.V13GainCFirstCalculus.coord_inner from ColdStartV13.V13GainCFirstCalculus
open private ColdStartV13.V13GainCFirstSandwich.scaled_split from ColdStartV13.V13GainCFirstSandwich

private theorem secondCuts_const (M : Endo I) (x : V I) (ρ : ℝ) :
    secondCuts ρ (fun _=>M) x 0 := by
  constructor <;> intro u v <;>
    simp [outputSplit₂,inputSplit₂,coeff₂,inverseD₂,action,iteratedFDeriv_const_of_ne]

set_option maxHeartbeats 850000 in
private theorem secondCuts_adjoint {F : V I→Endo I} {x : V I} {ρ c : ℝ}
    (hF : ContDiff ℝ ω F) (h : secondCuts ρ F x c) :
    secondCuts ρ (fun y=>(F y).adjoint) x c := by
  have hA : ContDiff ℝ ω (fun y=>(F y).adjoint) := (realAdjoint (I:=I)).contDiff.comp hF
  have he (v w : V I) :
      ρ^2 • inverseD₂ (fun y=>(F y).adjoint) x v w=(ρ^2 • inverseD₂ F x v w).adjoint := by
    rw [show inverseD₂ (fun y=>(F y).adjoint) x v w=d₂ (fun y=>(F y).adjoint) x v w from
      (d₂_eq_iterated _ hA x v w).symm,d₂_adjoint hF,
      show d₂ F x v w=inverseD₂ F x v w from d₂_eq_iterated F hF x v w]
    exact (map_smul (realAdjoint (I:=I)) (ρ^2) _).symm
  have hi : coeff₂ (fun v w=>ρ^2 • inverseD₂ (fun y=>(F y).adjoint) x v w) =
      swapEnds₂ (coeff₂ (fun v w=>ρ^2 • inverseD₂ F x v w)) := by
    funext i j k l
    simp only [coeff₂,swapEnds₂,he]
    rw [← ColdStartV13.V13GainCFirstCalculus.coord_inner i,← ColdStartV13.V13GainCFirstCalculus.coord_inner j,ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
  change twoCuts₂ _ _
  rw [hi,twoCuts₂_swapEnds]
  exact h

omit [DecidableEq I] in
private theorem scaled_twoCuts₂ (T : RankFour I) {c : ℝ} (h : twoCuts₂ T c) (b : ℝ) :
    twoCuts₂ (fun i j k l=>b*T i j k l) (|b| *c) :=
  ⟨ColdStartV13.V13GainCFirstSandwich.scaled_split b h.1,
   ColdStartV13.V13GainCFirstSandwich.scaled_split b h.2⟩

private theorem secondCuts_smul {F : V I→Endo I} {x : V I} {ρ c : ℝ}
    (hF : Differentiable ℝ F) (hD : DifferentiableAt ℝ (fderiv ℝ F) x)
    (h : secondCuts ρ F x c) (b : ℝ) :
    secondCuts ρ (fun y=>b • F y) x (|b| *c) := by
  have he : fderiv ℝ (fun y=>b • F y) = fun y=>b • fderiv ℝ F y := by
    funext y
    exact fderiv_fun_const_smul (hF y) b
  have hEq : coeff₂ (fun v w=>ρ^2 • inverseD₂ (fun y=>b • F y) x v w) =
      fun i j k l=>b*(coeff₂ (fun v w=>ρ^2 • inverseD₂ F x v w) i j k l) := by
    funext i j k l
    simp only [coeff₂,inverseD₂_nested,he,fderiv_fun_const_smul hD,smul_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  change twoCuts₂ _ _
  rw [hEq]
  exact scaled_twoCuts₂ _ h b

private theorem secondCuts_add {F G : V I→Endo I} {x : V I} {ρ f g : ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hFD : DifferentiableAt ℝ (fderiv ℝ F) x) (hGD : DifferentiableAt ℝ (fderiv ℝ G) x)
    (hF₂ : secondCuts ρ F x f) (hG₂ : secondCuts ρ G x g) :
    secondCuts ρ (fun y=>F y+G y) x (f+g) := by
  have he : fderiv ℝ (fun y=>F y+G y) = fun y=>fderiv ℝ F y+fderiv ℝ G y := by
    funext y
    exact fderiv_add (hF y) (hG y)
  have heD : fderiv ℝ (fun y=>fderiv ℝ F y+fderiv ℝ G y) x =
      fderiv ℝ (fderiv ℝ F) x + fderiv ℝ (fderiv ℝ G) x := fderiv_add hFD hGD
  have hEq : coeff₂ (fun v w=>ρ^2 • inverseD₂ (fun y=>F y+G y) x v w) =
      coeff₂ (fun v w=>ρ^2 • inverseD₂ F x v w + ρ^2 • inverseD₂ G x v w) := by
    funext i j k l
    simp only [coeff₂,inverseD₂_nested,he,heD,add_apply,smul_add]
  change twoCuts₂ _ _
  rw [hEq,coeff₂_add]
  exact twoCuts₂_add hF₂ hG₂

private theorem secondCuts_sub {F G : V I→Endo I} {x : V I} {ρ f g : ℝ}
    (hF : ContDiff ℝ ω F) (hG : ContDiff ℝ ω G)
    (hF₂ : secondCuts ρ F x f) (hG₂ : secondCuts ρ G x g) :
    secondCuts ρ (fun y=>F y-G y) x (f+g) := by
  have hHd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m:=ω) (by simp)).differentiable (by simp) x
  have h := secondCuts_smul (hG.differentiable (by simp)) hHd hG₂ (-1)
  have he : (fun y=>-G y)=(fun y=>(-1:ℝ) • G y) := by
    funext y
    exact (neg_one_smul ℝ (G y)).symm
  rw [← he,abs_neg,abs_one,one_mul] at h
  have hn : ContDiff ℝ ω (fun y=>-G y) := hG.neg
  simpa only [sub_eq_add_neg] using secondCuts_add
    (hF.differentiable (by simp)) (hn.differentiable (by simp))
    ((hF.fderiv_right (m:=ω) (by simp)).differentiable (by simp) x)
    ((hn.fderiv_right (m:=ω) (by simp)).differentiable (by simp) x) hF₂ h

set_option maxHeartbeats 1100000 in
private theorem secondCuts_skew {H : V I→Endo I} {x : V I} {ρ b c d : ℝ}
    (hH : ContDiff ℝ ω H) (h dg : Endo I) (hb : 0≤b)
    (hT : ‖h‖≤c) (hG : ‖dg‖≤d) (h₂ : secondCuts ρ H x b) :
    secondCuts ρ (fun y=>skew h dg (H y)) x (2*c*d*b) := by
  let LH := ((compL ℝ (V I) (V I) (V I)) h).comp
    ((compL ℝ (V I) (V I) (V I)).flip dg.adjoint)
  let LG := ((compL ℝ (V I) (V I) (V I)) dg).comp
    ((compL ℝ (V I) (V I) (V I)).flip h.adjoint)
  let R := LH ∘ H
  let S := LG ∘ H
  have hR : ContDiff ℝ ω R := LH.contDiff.comp hH
  have hS : ContDiff ℝ ω S := LG.contDiff.comp hH
  have hd' : ‖dg.adjoint‖≤d := by simpa only [LinearIsometryEquiv.norm_map] using hG
  have hc' : ‖h.adjoint‖≤c := by simpa only [LinearIsometryEquiv.norm_map] using hT
  have hc := (norm_nonneg h).trans hT
  have hd := (norm_nonneg dg).trans hG
  have heR (v w : V I) : ρ^2 • inverseD₂ R x v w =
      h*(ρ^2 • inverseD₂ H x v w)*dg.adjoint := by
    unfold inverseD₂ R
    rw [LH.iteratedFDeriv_comp_left hH.contDiffAt (by simp : (2:ℕ∞ω)≤ω)]
    let C := iteratedFDeriv ℝ 2 H x (Fin.snoc (fun _ : Fin 1=>v) w)
    change ρ^2 • (h*(C*dg.adjoint))=h*(ρ^2 • C)*dg.adjoint
    calc
      _ = h*(ρ^2 • (C*dg.adjoint)) := (Algebra.mul_smul_comm (ρ^2) h (C*dg.adjoint)).symm
      _ = _ := by rw [← Algebra.smul_mul_assoc,← mul_assoc]
  have heS (v w : V I) : ρ^2 • inverseD₂ S x v w =
      dg*(ρ^2 • inverseD₂ H x v w)*h.adjoint := by
    unfold inverseD₂ S
    rw [LG.iteratedFDeriv_comp_left hH.contDiffAt (by simp : (2:ℕ∞ω)≤ω)]
    let C := iteratedFDeriv ℝ 2 H x (Fin.snoc (fun _ : Fin 1=>v) w)
    change ρ^2 • (dg*(C*h.adjoint))=dg*(ρ^2 • C)*h.adjoint
    calc
      _ = dg*(ρ^2 • (C*h.adjoint)) := (Algebra.mul_smul_comm (ρ^2) dg (C*h.adjoint)).symm
      _ = _ := by rw [← Algebra.smul_mul_assoc,← mul_assoc]
  have hR₂ : secondCuts ρ R x (c*b*d) := by
    change twoCuts₂ _ _
    simp_rw [heR,coeff₂_mul_right,coeff₂_mul_left]
    exact twoCuts₂_rightMul hd (mul_nonneg hc hb) (linearSplit_cap _ hd')
      (twoCuts₂_leftMul hc hb (linearSplit_cap _ hT) h₂)
  have hS₂ : secondCuts ρ S x (d*b*c) := by
    change twoCuts₂ _ _
    simp_rw [heS,coeff₂_mul_right,coeff₂_mul_left]
    exact twoCuts₂_rightMul hc (mul_nonneg hd hb) (linearSplit_cap _ hc')
      (twoCuts₂_leftMul hd hb (linearSplit_cap _ hG) h₂)
  change secondCuts ρ (fun y=>R y-S y) x _
  rw [show 2*c*d*b=c*b*d+d*b*c by ring]
  exact secondCuts_sub hR hS hR₂ hS₂

set_option maxHeartbeats 1100000 in
theorem secondCuts_skewRead {J S : V I→Endo I} {x : V I} {ρ j₀ j₁ j₂ s₀ s₁ s₂ : ℝ}
    (hJ : ContDiff ℝ ω J) (hS : ContDiff ℝ ω S)
    (hj₁ : 0≤j₁) (hj₂ : 0≤j₂) (hs₁ : 0≤s₁) (hs₂ : 0≤s₂)
    (hJ₀ : ‖J x‖≤j₀) (hS₀ : ‖S x‖≤s₀)
    (hJ₁ : firstCuts ρ J x j₁) (hS₁ : firstCuts ρ S x s₁)
    (hJ₂ : secondCuts ρ J x j₂) (hS₂ : secondCuts ρ S x s₂) :
    secondCuts ρ (fun y=>skewRead (J y) (S y)) x
      (j₀^2*s₂+4*j₀*j₁*s₁+(2*j₀*j₂+2*j₁^2)*s₀) := by
  let Ja := fun y=>(J y).adjoint
  let R := fun y=>S y*Ja y
  have hJa : ContDiff ℝ ω Ja := (realAdjoint (I:=I)).contDiff.comp hJ
  have hR : ContDiff ℝ ω R := hS.mul hJa
  have hJa₀ : ‖Ja x‖≤j₀ := by simpa only [Ja,LinearIsometryEquiv.norm_map] using hJ₀
  have hJa₁ := firstCuts_adjoint (hJ.differentiable (by simp) x) hJ₁
  have hJa₂ := secondCuts_adjoint hJ hJ₂
  have hj₀ := (norm_nonneg (J x)).trans hJ₀
  have hs₀ := (norm_nonneg (S x)).trans hS₀
  have hR₀ : ‖R x‖≤s₀*j₀ := (norm_mul_le _ _).trans (mul_le_mul hS₀ hJa₀ (norm_nonneg _) hs₀)
  have hR₁ : firstCuts ρ R x (s₁*j₀+s₀*j₁) := by
    change firstCuts ρ (fun y=>(S y).comp (Ja y)) x _
    simpa only [add_comm (s₀*j₁) (s₁*j₀)] using
      firstCuts_comp ρ (hS.differentiable (by simp) x) (hJa.differentiable (by simp) x)
        hs₀ hj₀ hs₁ hj₁ hS₀ hJa₀ hS₁ hJa₁
  have hR₂ := secondCuts_mul hS hJa hs₁ hs₂ hj₁ hj₂ hS₀ hJa₀ hS₁ hJa₁ hS₂ hJa₂
  have hr₁ : 0≤s₁*j₀+s₀*j₁ := by positivity
  have hr₂ : 0≤s₂*j₀+2*s₁*j₁+s₀*j₂ := by positivity
  have h := secondCuts_mul hJ hR hj₁ hj₂ hr₁ hr₂ hJ₀ hR₀ hJ₁ hR₁ hJ₂ hR₂
  change secondCuts ρ (fun y=>J y*R y) x _
  convert h using 1
  ring

set_option maxHeartbeats 1600000 in
theorem exact_angular_second_of_rows {μ : Measure ℝ} {r ρ L a : ℝ}
    (hr : 0≤r) (hr₁ : r≤1) (hρ : 0<ρ) (ha : 0≤a) (ha₁ : a≤1/128) (hL : 2≤L)
    (M h : Endo I) (dg : ℝ→Endo I) (J H : ℝ→V I→Endo I)
    (hM : ‖M‖≤2/L) (hh : ‖h‖≤2/L)
    (hJ : ∀ t,ContDiff ℝ ω (J t)) (hH : ∀ t,ContDiff ℝ ω (H t))
    (hJ₀ : ∀ t y,‖J t y‖≤2) (hJ₁ : ∀ t y,firstCuts ρ (J t) y 128)
    (hJ₂ : ∀ t y,secondCuts ρ (J t) y 28672)
    (hH₀ : ∀ t y,‖H t y‖≤a) (hH₁ : ∀ t y,firstCuts ρ (H t) y (24*a))
    (hH₂ : ∀ t y,secondCuts ρ (H t) y (528*a))
    (hdg : StronglyMeasurable dg) (hJm : ∀ x,StronglyMeasurable (fun t=>J t x))
    (hHm : ∀ x,StronglyMeasurable (fun t=>H t x))
    (hi : Integrable (fun t=>‖dg t‖) μ) (hm : (∫ t,‖dg t‖ ∂μ)≤2) (x : V I) :
    Differentiable ℝ (assembly μ r M h dg J H) ∧
      Differentiable ℝ (fderiv ℝ (assembly μ r M h dg J H)) ∧
      secondCuts ρ (assembly μ r M h dg J H) x (L^18) := by
  have hLp : 0<L := by linarith
  let S := fun t y=>skew h (dg t) (H t y)
  let F := fun t y=>skewRead (J t y) (S t y)
  let m := fun t=>‖dg t‖
  let P := fun y=>∫ t,F t y ∂μ
  let b₀ := fun t=>16*a/L*m t
  let b₁ := fun t=>2432*a/L*m t
  let b₂ := fun t=>696576*a/L*m t
  have hm₀ (y : V I) : StronglyMeasurable (fun t=>F t y) := by
    let C := compL ℝ (V I) (V I) (V I)
    have hg' := ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable hdg
    have hJa := ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable (hJm y)
    have hR := C.continuous₂.comp_stronglyMeasurable ((hHm y).prodMk hg')
    have hR' := C.continuous₂.comp_stronglyMeasurable ((hHm y).prodMk
      (stronglyMeasurable_const (b:=h.adjoint)))
    have hP := C.continuous₂.comp_stronglyMeasurable
      ((stronglyMeasurable_const (b:=h)).prodMk hR)
    have hP' := C.continuous₂.comp_stronglyMeasurable (hdg.prodMk hR')
    have hS := hP.sub hP'
    exact C.continuous₂.comp_stronglyMeasurable ((hJm y).prodMk
      (C.continuous₂.comp_stronglyMeasurable (hS.prodMk hJa)))
  have hSa (t : ℝ) : ContDiff ℝ ω (S t) := by
    change ContDiff ℝ ω (fun y=>h*(H t y*(dg t).adjoint)-dg t*(H t y*h.adjoint))
    exact (contDiff_const.mul ((hH t).mul contDiff_const)).sub
      (contDiff_const.mul ((hH t).mul contDiff_const))
  have hFa (t : ℝ) : ContDiff ℝ ω (F t) :=
    (hJ t).mul ((hSa t).mul ((realAdjoint (I:=I)).contDiff.comp (hJ t)))
  have hSa₀ (t : ℝ) (y : V I) : ‖S t y‖≤2*a*(2/L)*m t :=
    ColdStartV13.V13GainPhysicalC.skew_norm h _ _ ha (hH₀ t y) hh
  have hFa₀ (t : ℝ) (y : V I) : ‖F t y‖≤b₀ t := calc
    _ ≤ 4*‖S t y‖ := ColdStartV13.V13GainPhysicalC.skewRead_norm _ _ (hJ₀ t y)
    _ ≤ 4*(2*a*(2/L)*m t) := mul_le_mul_of_nonneg_left (hSa₀ t y) (by norm_num)
    _ = _ := by dsimp [b₀]; ring
  have hSa₁ (t : ℝ) (y : V I) : firstCuts ρ (S t) y (2*(2/L)*m t*(24*a)) :=
    firstCuts_skew ((hH t).differentiable (by simp) y) h (dg t) ha
      (by positivity) (by positivity) (norm_nonneg _) (hH₀ t y) (hH₁ t y) hh le_rfl
  have hFa₁ (t : ℝ) (y : V I) : firstCuts ρ (F t) y (b₁ t) := by
    have h' := firstCuts_skewRead ((hJ t).differentiable (by simp) y)
      ((hSa t).differentiable (by simp) y) (by norm_num : (0:ℝ)≤2)
      (show 0≤2*a*(2/L)*m t by dsimp [m]; positivity)
      (by norm_num : (0:ℝ)≤128) (show 0≤2*(2/L)*m t*(24*a) by dsimp [m]; positivity)
      (hJ₀ t y) (hSa₀ t y) (hJ₁ t y) (hSa₁ t y)
    convert h' using 1; dsimp [b₁]; ring
  have hSa₂ (t : ℝ) (y : V I) : secondCuts ρ (S t) y (2*(2/L)*m t*(528*a)) :=
    secondCuts_skew (hH t) h (dg t) (by positivity) hh le_rfl (hH₂ t y)
  have hFa₂ (t : ℝ) (y : V I) : secondCuts ρ (F t) y (b₂ t) := by
    have h' := secondCuts_skewRead (hJ t) (hSa t) (by norm_num : (0:ℝ)≤128)
      (by norm_num : (0:ℝ)≤28672) (show 0≤2*(2/L)*m t*(24*a) by dsimp [m]; positivity)
      (show 0≤2*(2/L)*m t*(528*a) by dsimp [m]; positivity)
      (hJ₀ t y) (hSa₀ t y) (hJ₁ t y) (hSa₁ t y) (hJ₂ t y) (hSa₂ t y)
    convert h' using 1; dsimp [b₂]; ring
  have hP := signed_secondIntegral hρ F hFa hm₀ b₀ b₁ b₂ (hi.const_mul _) (hi.const_mul _)
    (hi.const_mul _) (fun t=>by dsimp [b₁,m]; positivity) (fun t=>by dsimp [b₂,m]; positivity)
    hFa₀ hFa₁ hFa₂ x
  have hPd : Differentiable ℝ P := hP.1
  have hPart := secondCuts_smul hPd (hP.2.1 x) hP.2.2 (r^2)
  have hb : |r^2| *(∫ t,b₂ t ∂μ)≤10884/L := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hcap : (∫ t,b₂ t ∂μ)≤10884/L := calc
      _ = (696576*a/L)*(∫ t,m t ∂μ) := integral_const_mul _ _
      _ ≤ (696576*a/L)*2 := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ (696576*(1/128:ℝ)/L)*2 := by gcongr
      _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left hcap (sq_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr hr₁))
  let End := fun y=>skewRead (J 1 y) M
  have haEnd : ContDiff ℝ ω End :=
    (hJ 1).mul (contDiff_const.mul ((realAdjoint (I:=I)).contDiff.comp (hJ 1)))
  have hEnd : secondCuts ρ End x (294912/L) := by
    have h' := secondCuts_skewRead (hJ 1) (contDiff_const (c:=M))
      (by norm_num : (0:ℝ)≤128) (by norm_num : (0:ℝ)≤28672)
      (le_refl (0:ℝ)) (le_refl (0:ℝ))
      (hJ₀ 1 x) hM (hJ₁ 1 x) (firstCuts_const M x ρ) (hJ₂ 1 x) (secondCuts_const M x ρ)
    convert h' using 1; ring
  have hDf : Differentiable ℝ (fun y=>r^2 • P y) := by
    change Differentiable ℝ ((r^2) • P)
    exact hPd.const_smul _
  have hDdf : Differentiable ℝ (fderiv ℝ (fun y=>r^2 • P y)) := by
    have he : fderiv ℝ (fun y=>r^2 • P y)=fun y=>r^2 • fderiv ℝ P y :=
      funext fun y=>fderiv_fun_const_smul (hPd y) _
    rw [he]
    change Differentiable ℝ ((r^2) • fderiv ℝ P)
    exact hP.2.1.const_smul _
  have hEdf : Differentiable ℝ (fderiv ℝ End) :=
    (haEnd.fderiv_right (m:=ω) (by simp)).differentiable (by simp)
  have hEd := haEnd.differentiable (by simp)
  have hTotal := secondCuts_add hEd hDf (hEdf x) (hDdf x)
    hEnd (twoCuts₂_mono hb hPart)
  refine ⟨hEd.add hDf,?_,?_⟩
  · have he : fderiv ℝ (assembly μ r M h dg J H) =
        fun y=>fderiv ℝ End y+fderiv ℝ (fun y=>r^2 • P y) y :=
      funext fun y=>fderiv_add (hEd y) (hDf y)
    rw [he]
    exact hEdf.add hDdf
  apply twoCuts₂_mono _ hTotal
  rw [← add_div]
  apply (div_le_iff₀ hLp).mpr
  have hp : (2:ℝ)^19≤L^19 := pow_le_pow_left₀ (by norm_num) hL 19
  rw [show (19:ℕ)=18+1 by decide,pow_succ] at hp
  norm_num at hp ⊢
  linarith

end
end ColdStartV13.V13GainCSecondSandwich
