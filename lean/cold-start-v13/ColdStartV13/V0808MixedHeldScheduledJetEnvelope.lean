import ColdStartV13.V0808MixedHeldNativeScheduledJetRead
import ColdStartV13.VisitActualRawGaussianBounds
import ColdStartV13.V0808InitialHeldScheduledFactors

/-! Polynomial times Gaussian domination for the genuine local
high-density position jet. The bound uses the same selected root chart,
the same original observed tape, and the actual true spare. -/
namespace ColdStartV13.V0808MixedHeldScheduledJetEnvelope
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped Topology MeasureTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw vol)
open ColdStartV13.VisitNativeTraceRead (atom peek peek_atom)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitFullArrayChart (replaceRow positive_C2_density_of_chart)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialHeldSideHaar (restore rootLift)
open ColdStartV13.V0808MixedHeldNativeOUPositionDerivative (positionJet)
open ColdStartV13.V0808MixedHeldNativeScheduledJetRead
  (insertSpare inverseRow inverseFilled jac inverse_read inverse_bound raw_jet)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "Y" => State d n
local notation "V" => (volume : Measure X)

theorem jac_ball (E : Y≃Y) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (a : A) (x₀ : X) :
    ∃ M : ℝ,0≤M ∧ ∀x∈Metric.closedBall x₀ 1,
      0≤jac E a x ∧ jac E a x≤M ∧ ‖fderiv ℝ (jac E a) x‖≤M := by
  let J := fun z : Y=>|(fderiv ℝ E.symm z).det|
  have hJ : ContDiff ℝ 2 J := by
    let : (vol d n).IsAddHaarMeasure := by unfold vol;infer_instance
    simpa only [J,mul_one] using (positive_C2_density_of_chart (vol d n) E hE hI
      (fun _=>1) contDiff_const (fun _=>zero_lt_one)).2.1
  have hPair : ContDiff ℝ 2 (fun x : X=>(x,a)) := contDiff_id.prodMk contDiff_const
  have hJa : ContDiff ℝ 2 (jac E a) := hJ.comp hPair
  have hC := isCompact_closedBall x₀ 1
  obtain ⟨M₁,hM₁⟩ := hC.exists_bound_of_continuousOn hJa.continuous.continuousOn
  obtain ⟨M₂,hM₂⟩ := hC.exists_bound_of_continuousOn
    ((hJa.fderiv_right (m:=1) (by norm_num)).continuous.continuousOn)
  let M := max 0 (max M₁ M₂)
  refine ⟨M,le_max_left _ _,fun x hx=>?_⟩
  exact ⟨abs_nonneg _, (le_abs_self _).trans
    ((hM₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))),
    (hM₂ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem point_bound (E : Y≃Y) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (j : Fin n) (ht : ∀y o,E (y+atom j o)=E y+atom j o)
    (hSp : ∀y,peek j (E y)=peek j y)
    (a : A) (ha : peek j ((0:X),a)=0) (x₀ : X)
    (f : Y→ℝ) (hf : Differentiable ℝ f) (hfP : ∀y,0≤f y)
    {C c D : ℝ} (hC : 0≤C) (hc : 0<c) (hD : 0≤D)
    (hF : ∀y,f y≤C*Real.exp (-c*‖y‖^2))
    (hF' : ∀y,‖fderiv ℝ f y‖≤D*(1+‖y‖)*f y) :
    let F := fun z : X×X=>obs E f (insertSpare j a z.1 z.2)
    ∃ L b : ℝ,0≤L ∧ 0<b ∧ ∀ x∈Metric.closedBall x₀ 1,∀o : X,
      ‖positionJet F x o‖≤L*(1+‖o‖)*Real.exp (-b*‖o‖^2) := by
  intro F
  obtain ⟨B,hB,hInv⟩ := inverse_bound E (hI.of_le (by norm_num)) j ht a x₀
  obtain ⟨M,hM,hJac⟩ := jac_ball E hE hI a x₀
  let H := 1+B+‖atom (d:=d) j‖
  let K := 1+‖peek (d:=d) j‖
  let b := c/K^2
  have hK : 0<K := by dsimp [K];positivity
  have hb : 0<b := by dsimp [b];positivity
  refine ⟨M*C*(D*H*B+1),b,by dsimp [H];positivity,hb,?_⟩
  intro x hx o
  let p := inverseFilled E j a o x
  obtain ⟨hInvZ,hInvD⟩ := hInv x hx o
  obtain ⟨hj₀,hj,hDj⟩ := hJac x hx
  have hRowD : ‖fderiv ℝ (inverseRow E a) x‖≤B := by
    rw [←(inverse_read E (hI.differentiable (by norm_num)) j ht a x o).2.1]
    exact hInvD
  have hRead : peek j p=o := by
    have h := hSp p
    have hp : E p=insertSpare j a x o := E.apply_symm_apply _
    rw [hp] at h
    change peek j ((x,a)+atom j o)=peek j p at h
    have h0 : peek j (x,a)=0 := ha
    rw [map_add,h0,peek_atom,ite_eq_left rfl,zero_add] at h
    exact h.symm
  have hSpareNorm : ‖o‖≤K*‖p‖ := by
    rw [←hRead]
    exact ((peek j).le_opNorm p).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  have hSq : ‖o‖^2/K^2≤‖p‖^2 := by
    rw [←div_pow]
    exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hK.le) ((div_le_iff₀ hK).2 (by simpa only [mul_comm] using hSpareNorm)) _
  have hExp : Real.exp (-c*‖p‖^2)≤Real.exp (-b*‖o‖^2) := by
    apply Real.exp_le_exp.mpr
    calc
      _≤ -c*(‖o‖^2/K^2) := mul_le_mul_of_nonpos_left hSq (neg_nonpos.mpr hc.le)
      _=_ := by unfold b; ring
  have hVal : f p≤C*Real.exp (-b*‖o‖^2) := (hF p).trans (mul_le_mul_of_nonneg_left hExp hC)
  have hGrowth : 1+‖p‖≤H*(1+‖o‖) := by
    change ‖p‖≤B+‖atom (d:=d) j‖*‖o‖ at hInvZ
    dsimp [H]
    nlinarith only [hInvZ,hB,norm_nonneg o,norm_nonneg (atom (d:=d) j),
      mul_nonneg hB (norm_nonneg o)]
  have hComp : ‖(fderiv ℝ f p).comp (fderiv ℝ (inverseRow E a) x)‖≤
      D*(H*(1+‖o‖))*f p*B := by
    refine (opNorm_comp_le _ _).trans ?_
    exact mul_le_mul ((hF' p).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGrowth hD) (hfP p))) hRowD (norm_nonneg _) (by have := hfP p;dsimp [H];positivity)
  have hJet := raw_jet E hE hI j ht f hf a x o
  change positionJet F x o=jac E a x •
    ((fderiv ℝ f p).comp (fderiv ℝ (inverseRow E a) x))+
      f p • fderiv ℝ (jac E a) x at hJet
  rw [hJet]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hj₀,Real.norm_of_nonneg (hfP p)]
  calc
    _≤M*(D*(H*(1+‖o‖))*f p*B)+f p*M :=
      add_le_add (mul_le_mul hj hComp (norm_nonneg _) hM)
        (mul_le_mul_of_nonneg_left hDj (hfP p))
    _=M*(D*H*B*(1+‖o‖)+1)*f p := by ring
    _≤M*(D*H*B*(1+‖o‖)+1)*(C*Real.exp (-b*‖o‖^2)) :=
      mul_le_mul_of_nonneg_left hVal (by dsimp [H];positivity)
    _≤M*C*(D*H*B+1)*(1+‖o‖)*Real.exp (-b*‖o‖^2) := by
      have h₁ : D*H*B*(1+‖o‖)+1≤(D*H*B+1)*(1+‖o‖) := by
        rw [add_mul,one_mul]
        linarith only [norm_nonneg o]
      have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0≤M*C*Real.exp (-b*‖o‖^2) by positivity)
      calc
        _=(M*C*Real.exp (-b*‖o‖^2))*(D*H*B*(1+‖o‖)+1) := by ring
        _≤_ := h₂.trans_eq (by ring)

private theorem gauss_integrable {b : ℝ} (hb : 0<b) :
    Integrable (fun o : X=>Real.exp (-b*‖o‖^2)) V := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b:=(b:ℂ)) (by simpa using hb) 0 (0:X)
  have hr := Complex.reCLM.integrable_comp h
  have hR : Integrable (fun o : X=>(Complex.exp (-(b:ℂ)*(↑(‖o‖^2:ℝ):ℂ))).re) V := by
    simpa only [ContinuousLinearMap.coe_comp,Function.comp_apply,Complex.reCLM_apply,
      zero_mul,add_zero,←Complex.ofReal_pow] using hr
  have hEq (o : X) : (Complex.exp (-(b:ℂ)*(↑(‖o‖^2:ℝ):ℂ))).re =
      Real.exp (-b*‖o‖^2) := by
    rw [←Complex.ofReal_neg,←Complex.ofReal_mul,Complex.exp_ofReal_re]
  simpa only [hEq] using hR

theorem envelope_integrable {b : ℝ} (hb : 0<b) (L : ℝ) :
    Integrable (fun o : X=>L*(1+‖o‖)*Real.exp (-b*‖o‖^2)) V := by
  let C := 2+2/b
  have hC : 0≤C := by dsimp [C];positivity
  have hG := (gauss_integrable (d:=d) (show 0<b/2 by positivity)).const_mul (|L| * C)
  refine hG.mono' (by fun_prop) (ae_of_all _ fun o=>?_ )
  let r := ‖o‖
  let u := b/2*r^2
  have hu : 0≤u := by dsimp [u];positivity
  have h₀ : 1≤Real.exp u := Real.one_le_exp hu
  have h₁ : u≤Real.exp u := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
  have h₂ : r^2≤(2/b)*Real.exp u := by
    calc
      _=(2/b)*u := by dsimp [u]; field_simp [hb.ne']
      _≤_ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have h₃ : 1+r≤C*Real.exp u := by
    calc
      _≤2+r^2 := by nlinarith only [sq_nonneg (r-1/2)]
      _≤2*Real.exp u+(2/b)*Real.exp u := add_le_add (by linarith only [h₀]) h₂
      _=_ := by dsimp [C];ring
  change ‖L*(1+r)*Real.exp (-b*r^2)‖≤|L| * C*Real.exp (-(b/2)*r^2)
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (by dsimp [r];positivity : 0≤1+r),
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _≤|L| * (C*Real.exp u)*Real.exp (-b*r^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)) (Real.exp_nonneg _)
    _=|L| * C*(Real.exp u*Real.exp (-b*r^2)) := by ring
    _=_ := by rw [←Real.exp_add]; congr 2; dsimp [u]; ring

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) :
    let n := (paddedRows C.p H nw g₁ g₂).length
    ∀ ζ : Fin n→ℝ, (∀i,0≤ζ i) → (∀i,ζ i≤1) →
    let M := State d (n+1)
    let i : Fin (n+1) := 0
    let j := Fin.last n
    ∀ E : M≃M, (∀y,E y=replaceRow (lift (basis i))
      (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
    let μ := rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ p
    ∃ f : M→ℝ, μ.map E=densityLaw (vol d (n+1)) f ∧ ContDiff ℝ 2 f ∧ (∀z,0<f z) ∧
      ∀ a : ArraySpace (n+1) d,peek j ((0:X),a)=0→∀x₀ : X,∃ B : X→ℝ,Integrable B V ∧
        ∀ x∈Metric.closedBall x₀ 1,∀ o : X,
          ‖positionJet (fun z : X×X=>f (restore j (a,z))) x o‖≤B o := by
  intro n ζ hζ₀ hζ₁ M i j E he μ
  have hn : 0<n := by simp [n,paddedRows]
  have hij : i≠j := fun h=>Nat.ne_of_lt hn (congrArg Fin.val h)
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hI⟩ := V0808InitialPositionSelectedChart.actual C ht i E he
  obtain ⟨hSp,hT⟩ := V0808InitialPhysicalSpareFixed.actual i j hij _ E he
  obtain ⟨g,hLaw,hg,hgP,⟨D,hD,hG⟩,Ca,c,_,_,hCa,hc,_,_,hUp,_⟩ :=
    VisitActualRawGaussianBounds.actual_native_raw_gaussian_bounds C.frame depth hξ hist step H nw
      time C.p1 g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol;infer_instance
  obtain ⟨hMap,hC,hPos⟩ := positive_C2_density_of_chart (vol d (n+1)) E hE hI g hg hgP
  have hActual : μ.map E=densityLaw (vol d (n+1)) (obs E g) := by unfold μ;rw [hLaw];exact hMap
  refine ⟨obs E g,hActual,hC,hPos,?_⟩
  intro a ha x₀
  obtain ⟨L,b,_,hb,hJet⟩ := point_bound E hE hI j hT hSp a ha x₀ g (hg.differentiable (by norm_num))
    (fun z=>(hgP z).le) hCa.le hc hD.le hUp hG
  refine ⟨fun o=>L*(1+‖o‖)*Real.exp (-b*‖o‖^2),envelope_integrable hb L,?_⟩
  have hIns (z : X×X) : insertSpare j a z.1 z.2=restore j (a,z) :=
    Prod.ext (add_zero _) rfl
  simpa only [hIns] using hJet

end
end ColdStartV13.V0808MixedHeldScheduledJetEnvelope
#assert_standard_axioms ColdStartV13.V0808MixedHeldScheduledJetEnvelope.point_bound
#print axioms ColdStartV13.V0808MixedHeldScheduledJetEnvelope.point_bound
#assert_standard_axioms ColdStartV13.V0808MixedHeldScheduledJetEnvelope.actual
#print axioms ColdStartV13.V0808MixedHeldScheduledJetEnvelope.actual
