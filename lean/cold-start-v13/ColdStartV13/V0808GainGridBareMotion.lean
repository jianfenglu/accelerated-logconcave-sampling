import ColdStartV13.V0808GainGridWideMark
import ColdStartV13.VisitCoefficientNativeSpeeds
import ColdStartV13.VisitCoefficientActiveBudget
import ColdStartV13.VisitCoefficientConcreteMatrices
import ColdStartV13.VisitClockMarkPolynomial

/-! Exact wide material motion for a selected *signed* cube row. Its
square is charged to its original cube bank alone, avoiding the unrelated
zero-window/physical-output replay. No selected mark or carrier law changes. -/
namespace ColdStartV13.V0808GainGridBareMotion
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientMaterialLaw (velocity)
open ColdStartV13.VisitCoefficientScheduledMaterial (motion)
open ColdStartV13.VisitCoefficientNativeSpeeds (local_vectors)
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot slot_at)
open ColdStartV13.VisitCoefficientEarlierCenters (noise)
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open ColdStartV13.VisitCoefficientPhysicalChart (center_smooth)
open ColdStartV13.VisitCoefficientBlockExtraction (localP localP_read)
open ColdStartV13.VisitCoefficientQuietDirections (chart translated tangent_quiet)
open ColdStartV13.VisitCoefficientActiveBudget (physical_gain)
open ColdStartV13.VisitCoefficientConcreteMatrices (cube cube_nonneg)
open ColdStartV13.V0808GainGridBsrcAlign (Bsrc Vsrc pick)
open ColdStartV13.V0808GainGridBareDirectional.Core (preadjoint gainRead along)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open ColdStartV13.VisitLocalOutputTableEnergy ColdStartV13.VisitLocalMomentumTableEnergy
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitClockMarkPolynomial
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.GaussianObservationTwo ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" => X×X
local notation "Y" => X×A

def coordinate (k : Option Bool×Fin d) : Y→L[ℝ]ℝ :=
  let J := PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) k.2
  match k.1 with
  | none => J.comp (ContinuousLinearMap.fst ℝ X A)
  | some false => J.comp ((ContinuousLinearMap.fst ℝ X X).comp
      (ContinuousLinearMap.snd ℝ X A))
  | some true => J.comp ((ContinuousLinearMap.snd ℝ X X).comp
      (ContinuousLinearMap.snd ℝ X A))

theorem coordinate_apply (k : Option Bool×Fin d) (y : Y) :
    coordinate k y=pick k y := by
  rcases k with ⟨_|b,k⟩
  · rfl
  · cases b <;> rfl

theorem derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E→Y) (x v : E) (hF : DifferentiableAt ℝ F x) (k : Option Bool×Fin d) :
    fderiv ℝ (fun y=>pick k (F y)) x v=pick k (fderiv ℝ F x v) := by
  simp only [←coordinate_apply]
  exact congrArg (fun D : E→L[ℝ]ℝ=>D v) (((coordinate k).hasFDerivAt.comp x hF.hasFDerivAt).fderiv)

theorem sq_sum (y : Y) :
    (∑ k : Option Bool×Fin d,(pick k y)^2) =
      ‖y.1‖^2+‖y.2.1‖^2+‖y.2.2‖^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool]
  simp only [pick,EuclideanSpace.real_norm_sq_eq]
  ring

theorem price (y : Y) : (∑ k : Option Bool×Fin d,(pick k y)^2)≤3*‖y‖^2 := by
  rw [sq_sum]
  have h (x : X) (hx : ‖x‖≤‖y‖) : ‖x‖^2≤‖y‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h₀ := h _ (norm_fst_le y)
  have h₁ := h _ ((norm_fst_le y.2).trans (norm_snd_le y))
  have h₂ := h _ ((norm_snd_le y.2).trans (norm_snd_le y))
  linarith only [h₀,h₁,h₂]

def bareP (C : Data d) := (10000*C.q⁻¹^8)^2

theorem bare_square (C : Data d) : (10*(1+4*rowBound C.p C.q))^2≤bareP C := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hq := C.frame.q_pos
  have hq' : C.q≤1/2 := (scheduled_row_inputs hA C.k16 (s:=C.s) rfl C.cut).2.2.1
  have h2 : 2≤C.q⁻¹ := by
    have hh := (inv_le_inv₀ (by norm_num : (0:ℝ)<1/2) hq).2 hq'
    norm_num at hh
    exact hh
  obtain ⟨hi,_,hrow⟩ := actual_velocity_prefactors hA C.k16 (s:=C.s) rfl C.cut
  change rowBound C.p C.q≤896*C.q⁻¹^5 at hrow
  have h5 : 1≤C.q⁻¹^5 := one_le_pow₀ (by exact hi)
  have h3 : (8:ℝ)≤C.q⁻¹^3 := by
    simpa only [show (2:ℝ)^3=8 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 3
  have h₅₈ : 8*C.q⁻¹^5≤C.q⁻¹^8 := calc
    _ ≤ C.q⁻¹^3*C.q⁻¹^5 := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring
  unfold bareP
  apply pow_le_pow_left₀ (by unfold rowBound; positivity) _ 2
  calc
    _ ≤ (35850:ℝ)*C.q⁻¹^5 := by linarith only [hrow,h5]
    _ ≤ 10000*(8*C.q⁻¹^5) := by linarith only [show 0≤C.q⁻¹^5 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₅₈ (by norm_num)

theorem eq_cube (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (x : X)
    (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    tableEnergy (gibbs (scaledPotential C.U C.a)) C.frame hr hr₁ (center C.frame x i l y)
      (WithLp.toLp 2 (readBlock (VisitCoefficientEarlierCenters.noise j).castSucc y,readBlock (active j).castSucc y)) v =
      cube C hr hr₁ (chart C.frame r x i l j y) v := by
  obtain ⟨hz,hw,hg⟩:=VisitCoefficientNativeChartData.state C.frame r x i l j y
  have hα : r • projectBlock none (chart C.frame r x i l j y)=center C.frame x i l y := by
    rw [hz,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  rw [cube,hα,hw,hg]
  rfl


/-- Regularity at the original same fixed θ, for both reference gains. -/
theorem smooth (C : Data d) {r g₁ g₂ : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : g₁^2+g₂^2<1)
    (u : Times) (θ : X→A≃ᵐA) (hθ : ∀x z,θ x z=z+correction C.frame hr hr1 u x z) :
    let U := scaledPotential C.U C.a
    let μ := gibbs U
    let Q := meanForce μ U (r*noiseScale g₁ g₂)
    let Q₀ := meanForce μ U r
    ContDiff ℝ 1 (fun y : Y=>preadjoint r g₁ g₂ (θ y.1) Q y.1 (Q₀ y.1) y.2) := by
  intro U μ Q Q₀
  let ψ := fun y : Y=>θ y.1 y.2
  let m := fun y : Y=>y.1+r • gainRead g₁ g₂ (ψ y)
  obtain ⟨hψ,_⟩ := V0808GainGridNativePiola.geometry C hr hr1 u θ hθ
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hm : ContDiff ℝ 1 m :=
    contDiff_fst.add (((gainRead g₁ g₂).contDiff.comp hψ₁).const_smul r)
  have hn : 0<noiseScale g₁ g₂ := Real.sqrt_pos.mpr (by
    unfold gainNorm
    rw [Real.sq_sqrt (by positivity)]
    exact sub_pos.mpr hg)
  have hQ : ContDiff ℝ 1 (Q ∘ m) :=
    (ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip
      C.x₀ C.hmode _ (mul_pos hr hn) 1).comp hm
  have hQ₀ : ContDiff ℝ 1 (Q₀ ∘ (Prod.fst : Y→X)) :=
    (ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip
      C.x₀ C.hmode _ hr 1).comp contDiff_fst
  let L : X→L[ℝ]A := along g₁ g₂
  have hAlong : ContDiff ℝ 1 (fun y : Y=>L ((Q ∘ m) y)) := by
    change ContDiff ℝ 1 ((L : X→A) ∘ Q ∘ m)
    exact L.contDiff.comp hQ
  change ContDiff ℝ 1 (fun y : Y=>((Q ∘ m) y-(Q₀ ∘ Prod.fst) y,
    r⁻¹ • (ψ y-y.2)+L ((Q ∘ m) y)))
  exact (hQ.sub hQ₀).prodMk (((hψ₁.sub contDiff_snd).const_smul r⁻¹).add hAlong)

set_option maxHeartbeats 650000 in
theorem vector (C : Data d) (x : X) {r g₁ g₂ : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : g₁^2+g₂^2<1)
    (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (u : Times) (θ : X→A≃ᵐA) (hθ : ∀x z,θ x z=z+correction C.frame hr hr1 u x z) :
    ContDiff ℝ 1 (Vsrc C x r g₁ g₂ i l j θ) := by
  let Wide := ArraySpace (Total C.p C.H+1) d
  let α : Wide→X := fun y=>center C.frame x i l y
  let R₀ : Wide→L[ℝ]X := readBlock (noise j).castSucc
  let R₁ : Wide→L[ℝ]X := readBlock (active j).castSucc
  let raw : Wide→Y := fun y=>(α y,R₀ y,R₁ y)
  let U := scaledPotential C.U C.a
  let μ := gibbs U
  let Q := meanForce μ U (r*noiseScale g₁ g₂)
  let Q₀ := meanForce μ U r
  let F : Y→Y := fun y=>preadjoint r g₁ g₂ (θ y.1) Q y.1 (Q₀ y.1) y.2
  have hC : ContDiff ℝ 1 α := (center_smooth C x i l).of_le (by simp)
  have hR₀ : ContDiff ℝ 1 (R₀ : Wide→X) := R₀.contDiff
  have hR₁ : ContDiff ℝ 1 (R₁ : Wide→X) := R₁.contDiff
  have hRaw : ContDiff ℝ 1 raw := hC.prodMk (hR₀.prodMk hR₁)
  have hF : ContDiff ℝ 1 F := smooth C hr hr1 hg u θ hθ
  have he : Vsrc C x r g₁ g₂ i l j θ=F ∘ raw := rfl
  rw [he]
  exact hF.comp hRaw

theorem source (C : Data d) (x : X) {r g₁ g₂ : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : g₁^2+g₂^2<1)
    (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (u : Times) (θ : X→A≃ᵐA) (hθ : ∀x z,θ x z=z+correction C.frame hr hr1 u x z)
    (k : Option Bool×Fin d) : ContDiff ℝ 1 (Bsrc C x r g₁ g₂ i l j θ k) := by
  have he : Bsrc C x r g₁ g₂ i l j θ k =
      (↑(coordinate k) : Y→ℝ) ∘ Vsrc C x r g₁ g₂ i l j θ :=
    funext fun y=>(coordinate_apply k _).symm
  rw [he]
  exact (coordinate k).contDiff.comp (vector C x hr hr1 hg i l j u θ hθ)

set_option maxHeartbeats 650000 in
/-- Frozen chronological center and literal W/G line. Every varying
point has the same retained local state; no conditioned refresh is used. -/
theorem along_current (C : Data d) (x : X) {r g₁ g₂ : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : g₁^2+g₂^2<1)
    (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (hj : ((physicalWeights C.p C.H).get j).1=ComparisonTableTree.Frame.nodePath i l)
    (ζ : Reduction C.p C.H) {s τ β : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hτ : τ∈Icc (0:ℝ) 1)
    (hβ : 1/2≤β^2) (μ : Measure X) (u : Times) (θ : X→A≃ᵐA)
    (hθ : ∀x z,θ x z=z+correction C.frame hr hr1 u x z) (y : ArraySpace (Total C.p C.H+1) d) :
    let e := full β (localRetained ζ j s τ)
    let h := tangent β (localRetained ζ j s τ) (localDirection ζ j s)
    let w := z μ β (normalizedRead β e y)
    let η := s*reduced C.p C.H ζ j
    let α := center C.frame x i l y
    let b := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
    let U := scaledPotential C.U C.a
    let μ₀ := gibbs U
    let Q := meanForce μ₀ U (r*noiseScale g₁ g₂)
    let Q₀ := meanForce μ₀ U r α
    fderiv ℝ (Vsrc C x r g₁ g₂ i l j θ) y (velocity μ β e h y)=
      η • fderiv ℝ (preadjoint r g₁ g₂ (θ α) Q α Q₀) b (0,w) := by
  intro e h w η α b U μ₀ Q Q₀
  let K := Vsrc C x r g₁ g₂ i l j θ
  let B := preadjoint r g₁ g₂ (θ α) Q α Q₀
  let W := velocity μ β e h y
  let D : A := (0,η • w)
  have hq := tangent_quiet ζ j β s τ w
  have hc (t : ℝ) : center C.frame x i l (y+t • W)=α :=
    translated C.frame x i l j hj y W hq t
  have hV := local_vectors (d:=d) C.p1 ζ j hs hτ hβ
  have hh := congrArg (fun L : X→L[ℝ] _ => L w) hV.2.2.2.2.2.1
  change localP j W=η • includeBlock (some true) w at hh
  have hW : readBlock (noise j).castSucc W=0 := by
    rw [←(localP_read j W).1,hh,map_smul]
    have hp : projectBlock (some false) (includeBlock (some true) w)=0 := by
      apply PiLp.ext
      intro ix
      simp
    rw [hp,smul_zero]
  have hG : readBlock (active j).castSucc W=η • w := by
    rw [←(localP_read j W).2.1,hh,map_smul,project_includeBlock]
  have hline : (fun t : ℝ=>K (y+t • W))=fun t=>B (b+t • D) := by
    funext t
    have hpair : (readBlock (noise j).castSucc (y+t • W),readBlock (active j).castSucc (y+t • W))=b+t • D := by
      apply Prod.ext
      · simp [b,D,map_add,map_smul,hW]
      · simp [b,D,map_add,map_smul,hG]
    change preadjoint r g₁ g₂ (θ (center C.frame x i l (y+t • W))) Q
      (center C.frame x i l (y+t • W)) (meanForce μ₀ U r (center C.frame x i l (y+t • W))) _=B _
    simp only [B,Q₀,hc,hpair]
  have hK := (vector C x hr hr1 hg i l j u θ hθ).differentiable_one y
  have hB : DifferentiableAt ℝ B b :=
    ((smooth C hr hr1 hg u θ hθ).comp (contDiff_const.prodMk contDiff_id)).differentiable_one b
  have h1 : HasDerivAt (fun t : ℝ=>y+t • W) W 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const W).const_add y
  have h2 : HasDerivAt (fun t : ℝ=>b+t • D) D 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add b
  have hk : HasFDerivAt K (fderiv ℝ K y) (y+(0:ℝ) • W) := by
    simpa using hK.hasFDerivAt
  have hb : HasFDerivAt B (fderiv ℝ B b) (b+(0:ℝ) • D) := by
    simpa using hB.hasFDerivAt
  have HL := hk.comp_hasDerivAt 0 h1
  have HR := hb.comp_hasDerivAt 0 h2
  change HasDerivAt (fun t : ℝ=>K (y+t • W)) (fderiv ℝ K y W) 0 at HL
  rw [hline] at HL
  have H := HL.unique HR
  change fderiv ℝ K y W=fderiv ℝ B b D at H
  rw [show D=η • ((0:X),w) from
    Prod.ext (show (0:X)=η • (0:X) from (smul_zero η).symm) rfl,map_smul] at H
  exact H

set_option maxHeartbeats 650000 in
/-- The actual signed-grid bare material uses the existing cube bill,
with the original radius, s and precision kept throughout. -/
theorem actual (C : Data d) (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) (τ : Icc (0:ℝ) 1) (μ : Measure X)
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p) (n : Cube C.p)
    (θ : X→A≃ᵐA) :
    let j := nodeSlot C i a
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let β := gain p
    let e := full β (localRetained ζ j s τ)
    let h := tangent β (localRetained ζ j s τ) (localDirection ζ j s)
    (∀ x b,θ x b=b+correction C.frame hr.1 hr.2 (boxNode n) x b) →
    ∀ y : ArraySpace (Total C.p C.H+1) d,
    let v := z μ β (normalizedRead β e y)
    let B₀ := Bsrc C x r (V0808GainGridWideMark.pairG₁ C.q (some n))
      (V0808GainGridWideMark.pairG₂ C.q C.L (some n)) i.val l j θ
    (∑ k : Option Bool×Fin d,(motion μ β e h B₀ k y)^2) ≤
      bareP C*C.a*(2*s)^2*cube C hr.1 hr.2 (chart C.frame r x i.val l j y) v := by
  intro j l r hr β e h hθ y v B₀
  let g₁ := V0808GainGridWideMark.pairG₁ C.q (some n)
  let g₂ := V0808GainGridWideMark.pairG₂ C.q C.L (some n)
  let K := 1+4*rowBound C.p C.q
  let η := s*reduced C.p C.H ζ j
  let α := center C.frame x i.val l y
  let b := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
  let U := scaledPotential C.U C.a
  let μ₀ := gibbs U
  let Q := meanForce μ₀ U (r*noiseScale g₁ g₂)
  let Q₀ := meanForce μ₀ U r α
  let T := chart C.frame r x i.val l j
  let U₀ := Vsrc C x r g₁ g₂ i.val l j θ
  let V₀ := fderiv ℝ U₀ y (velocity μ β e h y)
  let W₀ := fderiv ℝ (preadjoint r g₁ g₂ (θ α) Q α Q₀) b (0,v)
  let E := cube C hr.1 hr.2 (T y) v
  have hβ := (physical_gain hp).2.1
  have hβ₂ : (1/2:ℝ)≤β^2 := by
    rw [show β^2=p/(1+p) from hβ]
    apply (le_div_iff₀ (by linarith : 0<1+p)).mpr
    linarith
  have hv := local_vectors (d:=d) C.p1 ζ j ⟨hs.1.le,hs.2⟩ τ.property hβ₂
  have hη : |η|≤2*s := (sq_le_sq₀ (abs_nonneg _) (by linarith [hs.1])).mp
    (by rw [sq_abs]; exact hv.2.2.2.1)
  have hg := V0808GainGridWideMark.pair_disk C (some n)
  have hDV : V₀=η • W₀ := along_current C x hr.1 hr.2 hg i.val l j (slot_at C i a)
    ζ ⟨hs.1.le,hs.2⟩ τ.property hβ₂ μ (boxNode n) θ hθ y
  have hE : E=tableEnergy μ₀ C.frame hr.1 hr.2 α (WithLp.toLp 2 b) v :=
    (eq_cube C hr.1 hr.2 x i.val l j y v).symm
  have hW : ‖W₀‖≤5*K*Real.sqrt (C.a*E) := by
    rw [hE]
    change ‖fderiv ℝ (preadjoint r g₁ g₂ (θ α) Q α Q₀) b (0,v)‖ ≤ _
    rw [show (θ α : A→A)=fun z=>z+correction C.frame hr.1 hr.2 (boxNode n) α z from funext (hθ α)]
    exact V0808GainGridBareDirectional.actual C hr.1 hr.2 n α b v
  have hS := (vector C x hr.1 hr.2 hg i.val l j (boxNode n) θ hθ).differentiable_one y
  have he (k : Option Bool×Fin d) : motion μ β e h B₀ k y=pick k V₀ :=
    derivative U₀ y (velocity μ β e h y) hS k
  simp_rw [he]
  have hV : ‖V₀‖≤2*s*(5*K*Real.sqrt (C.a*E)) := by
    rw [hDV,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hη hW (norm_nonneg _) (by linarith [hs.1])
  have hNon : 0≤E := cube_nonneg C hr.1 hr.2 _ _
  have ha : 0≤C.a := C.pars.1.le
  have hb : 0≤C.a*(2*s)^2*E := mul_nonneg (mul_nonneg ha (sq_nonneg _)) hNon
  calc
    _ ≤ 3*‖V₀‖^2 := price V₀
    _ ≤ 3*(2*s*(5*K*Real.sqrt (C.a*E)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hV 2) (by norm_num)
    _ = 75*K^2*(C.a*(2*s)^2*E) := by
      simp only [mul_pow,Real.sq_sqrt (mul_nonneg ha hNon)]
      ring
    _ ≤ (10*K)^2*(C.a*(2*s)^2*E) := by
      apply mul_le_mul_of_nonneg_right _ hb
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num : (75:ℝ)≤10^2) (sq_nonneg K)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (bare_square C) hb).trans_eq (by ring)

end
end ColdStartV13.V0808GainGridBareMotion
