import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import ColdStartV13.KineticCurrentProjection
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Conditioning a base variable after appending Markov randomness. -/
namespace ColdStartV13.KineticMarkovProjection
open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section
variable {Ω S B E : Type*} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    [mB : MeasurableSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Appending a randomized endpoint depending only on Y conveys no
additional information about the base quantity. This holds for all
integrable Bochner-valued quantities, not just L² scores. -/
theorem condExp_append_markov (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω→S} (hY : Measurable Y) (K : Kernel S B) [IsMarkovKernel K]
    {f : Ω→E} (hf : Integrable f μ) :
    let ν := μ ⊗ₘ K.comap Y hY
    let obs := fun z : Ω×B => (Y z.1,z.2)
    (μ[f | mS.comap Y] ∘ Prod.fst) =ᵐ[ν]
       ν[f ∘ Prod.fst | (mS.prod mB).comap obs] := by
  dsimp only
  let κ := K.comap Y hY
  let ν := μ ⊗ₘ κ
  let obs := fun z : Ω×B => (Y z.1,z.2)
  let hobs : Measurable obs := (hY.comp measurable_fst).prodMk measurable_snd
  let m := mS.comap Y
  let : MeasurableSpace Ω := mΩ
  let g := μ[f | m]
  have hg : Integrable g μ := integrable_condExp
  have hfst : ν.map Prod.fst = μ := Measure.fst_compProd μ κ
  have liftI {q : Ω→E} (hq : Integrable q μ) : Integrable (q ∘ Prod.fst) ν :=
    (integrable_map_measure (show AEStronglyMeasurable q (ν.map Prod.fst) from by rw [hfst]; exact hq.aestronglyMeasurable) measurable_fst.aemeasurable).mp
      (show Integrable q (ν.map Prod.fst) from hfst.symm ▸ hq)
  have hG : StronglyMeasurable[m] g := stronglyMeasurable_condExp
  have hfst' : @Measurable (Ω×B) Ω ((mS.prod mB).comap obs) m Prod.fst := by
    apply measurable_iff_comap_le.mpr
    change (mS.comap Y).comap Prod.fst ≤ (mS.prod mB).comap obs
    rw [MeasurableSpace.comap_comp,show Y ∘ (Prod.fst : Ω×B→Ω) =
      (Prod.fst : S×B→S) ∘ obs from rfl,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  change (g ∘ Prod.fst) =ᵐ[ν] ν[f ∘ Prod.fst | (mS.prod mB).comap obs]
  refine ae_eq_condExp_of_forall_setIntegral_eq hobs.comap_le (liftI hf)
    (fun _ _ _ => (liftI hg).integrableOn) ?_ (hG.comp_measurable hfst').aestronglyMeasurable
  intro t ht _
  obtain ⟨u,hu,rfl⟩ := MeasurableSpace.measurableSet_comap.mp ht
  let a := fun s : S => (K s (Prod.mk s ⁻¹' u)).toReal
  let c := a ∘ Y
  have ha : Measurable a := (Kernel.measurable_kernel_prodMk_left (κ:=K) hu).ennreal_toReal
  have hc : StronglyMeasurable[m] c :=
    ha.stronglyMeasurable.comp_measurable
      (@measurable_iff_comap_le Ω S m mS Y |>.mpr le_rfl)
  have hcB : ∀ z, ‖c z‖ ≤ 1 := by
    intro z
    change ‖(K (Y z) (Prod.mk (Y z) ⁻¹' u)).toReal‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤)
      (prob_le_one : K (Y z) (Prod.mk (Y z) ⁻¹' u) ≤ 1)
  have hcalc {q : Ω→E} (hq : Integrable q μ) :
      (∫ z in obs ⁻¹' u, (q ∘ Prod.fst) z ∂ν) = ∫ z, c z • q z ∂μ := by
    rw [← integral_indicator (hobs hu),Measure.integral_compProd
      ((liftI hq).indicator (hobs hu))]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    have he : (fun b : B => (obs ⁻¹' u).indicator (q ∘ Prod.fst) (z,b)) =
        ((Prod.mk (Y z)) ⁻¹' u).indicator (fun _ : B => q z) := by
      funext b
      rfl
    change (∫ b, (obs ⁻¹' u).indicator (q ∘ Prod.fst) (z,b) ∂(κ z)) = c z • q z
    rw [he,integral_indicator (measurable_prodMk_left hu),setIntegral_const,Kernel.comap_apply]
    rfl
  rw [hcalc hg,hcalc hf]
  have hcf : Integrable (c • f) μ :=
    hf.bdd_smul 1 (ha.comp hY).aestronglyMeasurable (Eventually.of_forall hcB)
  have hPull := condExp_smul_of_aestronglyMeasurable_left hc.aestronglyMeasurable hcf hf
  exact (integral_congr_ae hPull.symm).trans (integral_condExp hY.comap_le)

section Current
open InnerProductSpace
open scoped RealInnerProductSpace
variable {N T F : Type*} [mN : MeasurableSpace N] [MeasurableSpace T]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Testing an integrable momentum with an L² randomized displacement,
under the larger observed σ-algebra, first projects the momentum back
to the base observed position. -/
theorem current_tested_append (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω→S} (hY : Measurable Y) (K : Kernel S B) [IsMarkovKernel K]
    {p : Ω→F} (hp : MemLp p 2 μ) {d : Ω×B→F}
    (hdM : StronglyMeasurable[(mS.prod mB).comap (fun z : Ω×B => (Y z.1,z.2))] d)
    (hd : MemLp d 2 (μ ⊗ₘ K.comap Y hY)) :
    (∫ z, inner ℝ (d z) (p z.1) ∂(μ ⊗ₘ K.comap Y hY)) =
      ∫ z, inner ℝ (d z) ((μ[p | mS.comap Y]) z.1) ∂(μ ⊗ₘ K.comap Y hY) := by
  let κ := K.comap Y hY
  let ν := μ ⊗ₘ κ
  let q := p ∘ (Prod.fst : Ω×B→Ω)
  let m := (mS.prod mB).comap (fun z : Ω×B => (Y z.1,z.2))
  let : MeasurableSpace (Ω×B) := mΩ.prod mB
  have hobs : Measurable (fun z : Ω×B => (Y z.1,z.2)) := (hY.comp measurable_fst).prodMk measurable_snd
  have hm : m ≤ mΩ.prod mB := hobs.comap_le
  have hpM : MemLp q 2 ν := hp.comp_measurePreserving
    ⟨measurable_fst,Measure.fst_compProd μ κ⟩
  let P := hpM.toLp q
  let D := hd.toLp d
  let Q := (condExpL2 F ℝ hm P : Lp F 2 ν)
  have hD : D =ᵐ[ν] d := hd.coeFn_toLp
  have hP : P =ᵐ[ν] q := hpM.coeFn_toLp
  have hQ : Q =ᵐ[ν] μ[p | mS.comap Y] ∘ (Prod.fst : Ω×B→Ω) :=
    (hpM.condExpL2_ae_eq_condExp hm).trans
      (condExp_append_markov μ hY K (hp.integrable (by norm_num))).symm
  have hi : inner ℝ Q D = inner ℝ P D :=
    inner_condExpL2_eq_inner_fun hm P D
      (hdM.aestronglyMeasurable.congr hD.symm)
  have hL : (∫ z, inner ℝ (d z) (p z.1) ∂ν) = inner ℝ P D := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP,hD] with z hpz hdz
    rw [hpz,hdz,real_inner_comm]
    rfl
  have hR : (∫ z, inner ℝ (d z) ((μ[p | mS.comap Y]) z.1) ∂ν) = inner ℝ Q D := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQ,hD] with z hpz hdz
    rw [hpz,hdz,real_inner_comm]
    rfl
  exact hL.trans (hi.symm.trans hR.symm)

/-- The same Cauchy–Schwarz bound for an actual endpoint drawn from a
kernel, with the raw transport half-cost increased by ε through Hₓ. -/
theorem current_bound_randomized {μ : Measure Ω} {ν : Measure N}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω→S} (hY : Measurable Y) {step : S×N→T} (hstep : Measurable step)
    (K : Kernel T B) [IsMarkovKernel K] {p : Ω→F} (hp : MemLp p 2 μ)
    {d : T×B→F} (hdM : StronglyMeasurable d)
    (hd : MemLp (fun z : (Ω×N)×B => d (step (Y z.1.1,z.1.2),z.2)) 2
      ((μ.prod ν) ⊗ₘ K.comap (fun z : Ω×N => step (Y z.1,z.2))
        (hstep.comp ((hY.comp measurable_fst).prodMk measurable_snd))))
    {ell m hx k : ℝ} (hℓ : 0 < ell) (hm : 0 < m) (hx₀ : 0 ≤ hx) (hk₀ : 0 ≤ k)
    (hD : (∫ z : (Ω×N)×B, ‖d (step (Y z.1.1,z.1.2),z.2)‖^2 ∂
      ((μ.prod ν) ⊗ₘ K.comap (fun z : Ω×N => step (Y z.1,z.2))
        (hstep.comp ((hY.comp measurable_fst).prodMk measurable_snd)))) ≤ 2*hx/m)
    (hP : (∫ z : Ω, ‖μ[p | mS.comap Y] z‖^2 ∂μ) ≤ 2*k) :
    (ell*Real.sqrt m)*|(∫ z : (Ω×N)×B, inner ℝ
      (d (step (Y z.1.1,z.1.2),z.2)) (p z.1.1) ∂
      ((μ.prod ν) ⊗ₘ K.comap (fun z : Ω×N => step (Y z.1,z.2))
        (hstep.comp ((hY.comp measurable_fst).prodMk measurable_snd))))/ell| ≤
      2*Real.sqrt (hx*k) := by
  let σ := μ.prod ν
  let YN := fun z : Ω×N => (Y z.1,z.2)
  have hYN : Measurable YN := (hY.comp measurable_fst).prodMk measurable_snd
  let K' := K.comap step hstep
  let P := σ ⊗ₘ K'.comap YN hYN
  have hK : K'.comap YN hYN = K.comap (fun z : Ω×N => step (Y z.1,z.2)) (hstep.comp hYN) := by
    ext z u
    simp only [K',Kernel.comap_apply]
    rfl
  let D := fun z : (Ω×N)×B => d (step (YN z.1),z.2)
  have hdm : StronglyMeasurable[((mS.prod mN).prod mB).comap (fun z : (Ω×N)×B => (YN z.1,z.2))] D := by
    let h : Measurable (fun z : (S×N)×B => (step z.1,z.2)) :=
      (hstep.comp measurable_fst).prodMk measurable_snd
    exact (hdM.comp_measurable h).comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have hD' : MemLp D 2 P := by unfold P; rw [hK]; exact hd
  have hI : (∫ z, ‖D z‖^2 ∂P) ≤ 2*hx/m := by unfold P; rw [hK]; exact hD
  have hpσ : MemLp (p ∘ (Prod.fst : Ω×N→Ω)) 2 σ := hp.comp_fst ν
  have hEq := current_tested_append σ hYN K' hpσ hdm hD'
  have hM : (mS.prod mN).comap YN = (mS.comap Y).prod mN := by
    change (mS.prod mN).comap (Prod.map Y id) = _
    rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id]
  change (∫ z, inner ℝ (D z) (p z.1.1) ∂P) =
    (∫ z, inner ℝ (D z) (σ[p ∘ Prod.fst | (mS.prod mN).comap YN] z.1) ∂P) at hEq
  rw [hM] at hEq
  have hmY : mS.comap Y ≤ mΩ := hY.comap_le
  have hCond := ColdStartV13.OUMarkov.condExp_prod_fst (ν:=ν) hmY (hp.integrable (by norm_num))
  have hMP : MeasurePreserving (Prod.fst : (Ω×N)×B→Ω×N) P σ :=
    ⟨measurable_fst,Measure.fst_compProd σ (K'.comap YN hYN)⟩
  have hEqP := hMP.quasiMeasurePreserving.ae_eq_comp hCond
  have hEq' : (∫ z, inner ℝ (D z) (p z.1.1) ∂P) =
      ∫ z, inner ℝ (D z) (μ[p | mS.comap Y] z.1.1) ∂P := by
    refine hEq.trans (integral_congr_ae ?_)
    exact hEqP.mono (fun z hz => congrArg (inner ℝ (D z)) hz)
  have hProj := ((ColdStartV13.OUProjection.memLp_condExp hmY hp).comp_fst ν).comp_measurePreserving hMP
  have hNorm : (∫ z : (Ω×N)×B, ‖μ[p | mS.comap Y] z.1.1‖^2 ∂P) ≤ 2*k := by
    have hn := ((ColdStartV13.OUProjection.memLp_condExp hmY hp).comp_fst ν).integrable_norm_pow' (p:=2)
    have hnM : AEStronglyMeasurable (fun z : Ω×N => ‖μ[p | mS.comap Y] z.1‖^2)
        (P.map Prod.fst) := by rw [hMP.map_eq]; exact hn.aestronglyMeasurable
    calc
      _ = (∫ z : Ω×N, ‖μ[p | mS.comap Y] z.1‖^2 ∂(P.map Prod.fst)) :=
        (integral_map measurable_fst.aemeasurable hnM).symm
      _ = ∫ z : Ω, ‖μ[p | mS.comap Y] z‖^2 ∂μ := by
        rw [hMP.map_eq]
        simpa only [σ,probReal_univ,one_smul] using
          (integral_fun_fst (μ:=μ) (ν:=ν) (fun z : Ω => ‖μ[p | mS.comap Y] z‖^2))
      _ ≤ 2*k := hP
  unfold P at hEq'
  rw [hK] at hEq'
  rw [show (fun z : (Ω×N)×B => inner ℝ (d (step (Y z.1.1,z.1.2),z.2)) (p z.1.1)) =
      (fun z => inner ℝ (D z) (p z.1.1)) by rfl,hEq']
  have h := (ColdStartV13.KineticCurrentNorm.current_pairing_bound P hD' hProj
    hℓ hm hx₀ hk₀ hI hNorm).1
  unfold P at h
  rwa [hK] at h

end Current

end
end ColdStartV13.KineticMarkovProjection

#print axioms ColdStartV13.KineticMarkovProjection.condExp_append_markov

#print axioms ColdStartV13.KineticMarkovProjection.current_tested_append
#print axioms ColdStartV13.KineticMarkovProjection.current_bound_randomized
