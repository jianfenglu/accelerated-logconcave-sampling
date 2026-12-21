import ColdStartV13.VisitObservationBochner
import ColdStartV13.WeightedSobolevCutoff
import ColdStartV13.VisitInitialDivergenceTower
namespace ColdStartV13.VisitObservationBochnerClosure
open MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.VisitObservationBochner ColdStartV13.GaussianObservation
open ColdStartV13.GaussianSobolev ColdStartV13.ObservationVelocity ColdStartV13.WeightedRowBochner
open private ColdStartV13.WeightedSobolevCutoff.χ ColdStartV13.WeightedSobolevCutoff.χ_smooth ColdStartV13.WeightedSobolevCutoff.χ_support ColdStartV13.WeightedSobolevCutoff.χ_mem ColdStartV13.WeightedSobolevCutoff.χ_bound ColdStartV13.WeightedSobolevCutoff.χ_approx from ColdStartV13.WeightedSobolevCutoff
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "χ" => ColdStartV13.WeightedSobolevCutoff.χ («E»:=E)

private theorem fatou_price {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (f:ℕ→X→ℝ) (F:X→ℝ) (b:ℕ→ℝ) (B:ℝ)
    (hf:∀ n,Integrable (fun x=>(f n x)^2) μ)
    (hFm:AEStronglyMeasurable F μ) (hpt:∀ x,∀ᶠ n in atTop,f n x=F x)
    (hprice:∀ n,(∫ x,(f n x)^2 ∂μ)≤b n) (hlim:Tendsto b atTop (𝓝 B)) :
    MemLp F 2 μ ∧ (∫ x,(F x)^2 ∂μ)≤B := by
  let q := fun n x=> ENNReal.ofReal ((f n x)^2)
  have hliminf (x:X) : atTop.liminf (fun n=>q n x) = ENNReal.ofReal ((F x)^2) := by
    apply Filter.Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    exact (hpt x).mono (fun n hn => by simp [q,hn])
  have hfat := lintegral_liminf_le' (u:=(atTop:Filter ℕ)) (fun n=>(ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hf n).aemeasurable))
  change (∫⁻ x,atTop.liminf (fun n=>q n x) ∂μ) ≤ atTop.liminf (fun n=>∫⁻ x,q n x ∂μ) at hfat
  simp_rw [hliminf] at hfat
  have hen (n:ℕ) : (∫⁻ x,q n x ∂μ) ≤ ENNReal.ofReal (b n) := by
    rw [show (∫⁻ x,q n x ∂μ)=ENNReal.ofReal (∫ x,(f n x)^2 ∂μ) from
      (ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all _ fun x=>sq_nonneg _)).symm]
    exact ENNReal.ofReal_le_ofReal (hprice n)
  have hcap : (∫⁻ x, ENNReal.ofReal ((F x)^2) ∂μ) ≤ ENNReal.ofReal B := by
    refine hfat.trans ((Filter.liminf_le_liminf (Eventually.of_forall hen)).trans_eq ?_)
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim).liminf_eq
  have hfin : HasFiniteIntegral (fun x=>(F x)^2) μ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x=>sq_nonneg _)).2 (hcap.trans_lt ENNReal.ofReal_lt_top)
  have hI : Integrable (fun x=>(F x)^2) μ := ⟨hFm.pow 2,hfin⟩
  have hB : 0≤B := ge_of_tendsto hlim (Eventually.of_forall fun n=>(integral_nonneg (fun _=>sq_nonneg _)).trans (hprice n))
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x=>sq_nonneg _)] at hcap
  exact ⟨(memLp_two_iff_integrable_sq hFm).2 hI,(ENNReal.ofReal_le_ofReal_iff hB).1 hcap⟩

private def trunc (u:E→ℝ) (n:ℕ) (z:E) := χ n z*u z
omit [DecidableEq ι] in
private theorem trunc_smooth (u:E→ℝ) (hu:ContDiff ℝ 2 u) (n:ℕ) : ContDiff ℝ 2 (trunc u n) :=
  ((ColdStartV13.WeightedSobolevCutoff.χ_smooth n).of_le (by simp)).mul hu

omit [DecidableEq ι] in
private theorem trunc_compact (u:E→ℝ) (n:ℕ) : HasCompactSupport (trunc u n) :=
  (ColdStartV13.WeightedSobolevCutoff.χ_support n).mul_right

private theorem trunc_partial (u:E→ℝ) (hu:ContDiff ℝ 2 u) (n:ℕ) (j:ι) (x:E) :
    partialD j (trunc u n) x=χ n x*partialD j u x + u x*partialD j (χ n) x := by
  have hχ := ((ColdStartV13.WeightedSobolevCutoff.χ_smooth n).differentiable (by simp) x)
  have hd := hu.differentiable (by norm_num) x
  change fderiv ℝ (fun t=>χ n t*u t) x (basisDir j)=_
  rw [fderiv_fun_mul hχ hd]
  simp [partialD,add_comm]

private theorem cut_evol (u:E→ℝ) (hu:ContDiff ℝ 2 u) (x:E) :
    ∀ᶠ n in atTop,trunc u n x=u x ∧ ∀ j,partialD j (trunc u n) x=partialD j u x := by
  filter_upwards [ColdStartV13.WeightedSobolevCutoff.χ_approx x] with n hn
  exact ⟨by simp [trunc,hn.1],fun j=>by rw [trunc_partial u hu]; simp [partialD,hn.1,hn.2]⟩

private theorem partial_C (u:E→ℝ) (hu:ContDiff ℝ 2 u) (j:ι) : Continuous (partialD j u) :=
  ((hu.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).continuous

private theorem trunc_price_limit (ν:Measure E) (u:E→ℝ) (hu:ContDiff ℝ 2 u)
    (hi:Integrable (fun z=>(u z)^2) ν) :
    Tendsto (fun n:ℕ=>∫ z,(trunc u n z)^2 ∂ν) atTop (𝓝 (∫ z,(u z)^2 ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun z=>(u z)^2)
    (fun n=>((trunc_smooth u hu n).continuous.pow 2).aestronglyMeasurable) hi
  · intro n
    exact ae_of_all _ (fun z=>by
      have hm := ColdStartV13.WeightedSobolevCutoff.χ_mem n z
      change ‖(trunc u n z)^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _),trunc,mul_pow]
      apply mul_le_of_le_one_left (sq_nonneg _)
      nlinarith [hm.1,hm.2,mul_nonneg hm.1 (sub_nonneg.mpr hm.2)])
  · exact ae_of_all _ (fun z=>tendsto_const_nhds.congr' ((cut_evol u hu z).mono (fun n h=>by simp [h.1])))

private theorem trunc_deriv_price_limit (ν:Measure E) (u:E→ℝ) (hu:ContDiff ℝ 2 u)
    (hi:Integrable (fun z=>(u z)^2) ν) (j:ι) (hd:Integrable (fun z=>(partialD j u z)^2) ν) :
    Tendsto (fun n:ℕ=>∫ z,(partialD j (trunc u n) z)^2 ∂ν) atTop (𝓝 (∫ z,(partialD j u z)^2 ∂ν)) := by
  obtain ⟨C,hC,hb⟩ := ColdStartV13.WeightedSobolevCutoff.χ_bound («E»:=E)
  let G := fun x:E=>2*((partialD j u x)^2+C^2*(u x)^2)
  have hG : Integrable G ν := (hd.add (hi.const_mul (C^2))).const_mul 2
  apply tendsto_integral_of_dominated_convergence G
    (fun n=>((partial_C _ (trunc_smooth u hu n) j).pow 2).aestronglyMeasurable) hG
  · intro n
    exact ae_of_all _ (fun x=>by
      have hm := ColdStartV13.WeightedSobolevCutoff.χ_mem n x
      have hC' : |partialD j (χ n) x|≤C := by
        have h:= (fderiv ℝ (χ n) x).le_opNorm (basisDir j)
        simpa [partialD,Real.norm_eq_abs,basisDir,EuclideanSpace.single] using h.trans
          (mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _))
      let d := partialD j u x
      let k := partialD j (χ n) x
      have hK : k^2≤C^2 := (sq_le_sq).2 (hC'.trans_eq (abs_of_nonneg hC.le).symm)
      have hm₂ : (χ n x)^2≤1 := by nlinarith [hm.1,hm.2,mul_nonneg hm.1 (sub_nonneg.mpr hm.2)]
      change ‖(partialD j (trunc u n) x)^2‖ ≤ G x
      rw [Real.norm_of_nonneg (sq_nonneg _),trunc_partial u hu]
      change (χ n x*d+u x*k)^2≤2*(d^2+C^2*(u x)^2)
      nlinarith only [sq_nonneg (χ n x*d-u x*k),mul_le_mul_of_nonneg_right hm₂ (sq_nonneg d),
        mul_le_mul_of_nonneg_right hK (sq_nonneg (u x))])
  · exact ae_of_all _ (fun x=>tendsto_const_nhds.congr' ((cut_evol u hu x).mono (fun n h=>by simp [h.2 j])))

/-- True noise-precision Bochner inequality with no compact-support,
divergence-energy, boundary-trace or tail assumptions. The C² flux rows
need only their incoming L² Sobolev norm: finite energy and sharp
dimension-free cost of the resulting moving weighted divergence follow. -/
theorem actual_observation_bochner (μ:Measure E) [IsProbabilityMeasure μ] (X:E)
    {r s g:ℝ} (hr:0<r) (hs:0<s) (hg:s^2+g^2=1)
    (U:ι→E→ℝ) (hU:∀ i,ContDiff ℝ 2 (U i))
    (hR:∀ i,MemLp (U i) 2 (linearObservationJoint μ X r g s).fst)
    (hD:∀ i j,MemLp (partialD j (U i)) 2 (linearObservationJoint μ X r g s).fst) :
    let W := obsPotential μ X r g s
    let ν := (linearObservationJoint μ X r g s).fst
    MemLp (WeightedRowBochner.divergence W U) 2 ν ∧
    (∫ z,(WeightedRowBochner.divergence W U z)^2 ∂ν) ≤
      s⁻¹^2*(∑ i, ∫ z,(U i z)^2 ∂ν) +
      ∑ i,∑ j, ∫ z,(partialD j (U i) z)^2 ∂ν := by
  intro W ν
  have hW : ContDiff ℝ 2 W := obs_contDiff μ X g hr hs
  let : IsProbabilityMeasure (linearObservationJoint μ X r g s) := ForceMixing.scalarObservation_probability μ X hr g s
  let : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let Vn := fun n i=>trunc (U i) n
  let δ := WeightedRowBochner.divergence W
  let price := fun (V:ι→E→ℝ)=>s⁻¹^2*(∑ i,∫ z,(V i z)^2 ∂ν)+∑ i,∑ j,∫ z,(partialD j (V i) z)^2 ∂ν
  have hC (n:ℕ) (i:ι) : ContDiff ℝ 2 (Vn n i) := trunc_smooth _ (hU i) n
  have hK (n:ℕ) (i:ι) : HasCompactSupport (Vn n i) := trunc_compact _ n
  have hcap (n:ℕ) : (∫ z,(δ (Vn n) z)^2 ∂ν) ≤ price (Vn n) :=
    actual_observation_bochner_compact μ X hr hs hg _ (hC n) (hK n)
  have hcont (R:ι→E→ℝ) (h:∀ i,ContDiff ℝ 2 (R i)) (i:ι) :
      Continuous (WeightedRowBochner.adjoint W i (R i)) :=
    ((partial_C W hW i).mul (h i).continuous).sub (partial_C (R i) (h i) i)
  have hsupp (n:ℕ) (i:ι) : HasCompactSupport (WeightedRowBochner.adjoint W i (Vn n i)) :=
    (hK n i).mul_left.sub ((hK n i).fderiv_apply ℝ (basisDir i))
  have hi (n:ℕ) : Integrable (fun z=>(δ (Vn n) z)^2) ν := by
    apply MemLp.integrable_sq
    exact memLp_finsetSum univ (fun i _ => (hcont (Vn n) (hC n) i).memLp_of_hasCompactSupport (hsupp n i))
  have hδ : Continuous (δ U) := continuous_finsetSum univ (fun i _ => hcont U hU i)
  have he (z:E) : ∀ᶠ n in atTop,δ (Vn n) z=δ U z := by
    have all : ∀ᶠ n in atTop, ∀ i, Vn n i z=U i z ∧ ∀ j,partialD j (Vn n i) z=partialD j (U i) z :=
      eventually_all.2 (fun i=>cut_evol (U i) (hU i) z)
    filter_upwards [all] with n hn
    exact Finset.sum_congr rfl (fun i _ => by simp only [WeightedRowBochner.adjoint,(hn i).1,(hn i).2 i])
  have hp : Tendsto (fun n=>price (Vn n)) atTop (𝓝 (price U)) := by
    exact ((tendsto_finsetSum univ (fun i _=>trunc_price_limit ν _ (hU i) (hR i).integrable_sq)).const_mul _).add
      (tendsto_finsetSum univ (fun i _=>tendsto_finsetSum univ (fun j _=>trunc_deriv_price_limit ν _ (hU i)
        (hR i).integrable_sq j (hD i j).integrable_sq)))
  exact fatou_price ν (fun n=>δ (Vn n)) _ _ _ hi hδ.aestronglyMeasurable he hcap hp

open ColdStartV13.VisitInitialDivergenceTower ColdStartV13.VisitInitialMovingDivergence
open ColdStartV13.VisitInitialObservationPotential ColdStartV13.VisitInitialLieForce
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge
open ColdStartV13.ForceMixing ColdStartV13.GainActualForwardClock
open private ColdStartV13.VisitInitialDivergenceTower.advance_smooth ColdStartV13.VisitInitialDivergenceTower.kernel_smooth ColdStartV13.VisitInitialDivergenceTower.domain_open from ColdStartV13.VisitInitialDivergenceTower
open private ColdStartV13.VisitInitialObservationPotential.potential_smooth from ColdStartV13.VisitInitialObservationPotential

/-- In the initial leg all orders of the true Lie-jet energy are now
reduced to the incoming first spatial Sobolev norm of the concrete
recursively computed flux. This is not yet a growth estimate in n. -/
theorem actual_jet_row_energy {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) (k:ι) (n:ℕ) (v:ℝ) (hv:(v/2)^2<1) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let b := drift F X
    let g := v/2
    let s := Real.sqrt (1-g^2)
    let ν := (linearObservationJoint (gibbs F) X 1 g s).fst
    let R := fun i (z:E)=>advance b (kernel f X k) n i (v,z)
    let q := fun z:E=>jet f X (n+1) (v,z) k
    (∀ i,MemLp (R i) 2 ν) → (∀ i j,MemLp (partialD j (R i)) 2 ν) →
    MemLp q 2 ν ∧ (∫ z,(q z)^2 ∂ν) ≤ s⁻¹^2*(∑ i,∫ z,(R i z)^2 ∂ν) +
      ∑ i,∑ j,∫ z,(partialD j (R i) z)^2 ∂ν := by
  intro F f b g s ν R q hr hd
  let P := ℝ×E
  have hZ := scaled_integrable (show 0<(a:ℝ) from ha)
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  have hs : 0<s := Real.sqrt_pos.mpr (sub_pos.mpr hv)
  have hsg : s^2+g^2=1 := by rw [show s^2=1-g^2 from Real.sq_sqrt (sub_nonneg.mpr hv.le)]; ring
  let W := obsPotential (gibbs F) X 1 g s
  let A := advance b (kernel f X k) n
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)) :=
    contDiffOn_infty.2 (fun m=>actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode m)
  have hb : ContDiffOn ℝ ∞ b domain := by
    apply contDiffOn_infty.2
    exact fun m p hp=>(actual_drift_smooth hk ha hU hsc hLip x₀ hmode X p hp m).contDiffWithinAt
  have hA (i:ι):ContDiffOn ℝ ∞ (A i) domain :=
    ColdStartV13.VisitInitialDivergenceTower.advance_smooth b _ hb
      (fun j=>ColdStartV13.VisitInitialDivergenceTower.kernel_smooth X k j hf) n i
  have ha' (i:ι) (z:E) := (hA i).contDiffAt (ColdStartV13.VisitInitialDivergenceTower.domain_open.mem_nhds (show (v,z)∈domain from hv))
  have hR (i:ι):ContDiff ℝ 2 (R i) := contDiff_iff_contDiffAt.2
    (fun z=>(ha' i z).of_le (by simp) |>.comp z (contDiffAt_const.prodMk contDiffAt_id))
  have hslot (u:P→ℝ) (z:E) (j:ι) (h:DifferentiableAt ℝ u (v,z)) :
      di j u (v,z)=partialD j (fun w:E=>u (v,w)) z := by
    have hc : HasFDerivAt (fun w:E=>(v,w)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact (congrArg (fun C:E→L[ℝ]ℝ=>C (basisDir j)) (h.hasFDerivAt.comp z hc).fderiv).symm
  have hW : (fun z:E=>VisitInitialObservationPotential.potential F X (v,z))=W := by
    funext z; simp [W,obsPotential,VisitInitialObservationPotential.potential,g,s,shiftedCenter]
  have he : q=WeightedRowBochner.divergence W R := by
    funext z
    rw [show q z=adj (fun i=>di i (VisitInitialObservationPotential.potential F X)) A (v,z) from
      actual_jet_divergence_tower hk ha hU hsc hLip x₀ hmode X k n _ hv]
    apply Finset.sum_congr rfl
    intro i _
    have hpot := (ColdStartV13.VisitInitialObservationPotential.potential_smooth hZ X (v,z) hv 1).differentiableAt one_ne_zero
    change di i (VisitInitialObservationPotential.potential F X) (v,z) * A i (v,z) - di i (A i) (v,z) = _
    rw [hslot (VisitInitialObservationPotential.potential F X) z i hpot,hW,hslot (A i) z i ((ha' i z).differentiableAt (by simp))]
    rfl
  rw [he]
  exact actual_observation_bochner (gibbs F) X zero_lt_one hs hsg R hR hr hd

end
end ColdStartV13.VisitObservationBochnerClosure
