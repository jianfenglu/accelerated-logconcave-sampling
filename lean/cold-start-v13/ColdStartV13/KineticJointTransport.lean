import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticParameterGrid
import ColdStartV13.KineticSeedCouplings
import ColdStartV13.KineticSeedCost
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Jointly measurable uniformly near-optimal plans on common seed spaces. -/
namespace ColdStartV13.KineticJointTransport
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.TransportFromLSI ColdStartV13.KineticVariancePlan
open ColdStartV13.KineticParameterGrid ColdStartV13.KineticSeedCouplings ColdStartV13.KineticSeedCost
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
variable {S A B E : Type*} [MeasurableSpace S] [Nonempty S]
    [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace A] [StandardBorelSpace B]
    [Nonempty A] [Nonempty B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]

omit [StandardBorelSpace A] [StandardBorelSpace B] [Nonempty A] [Nonempty B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
private theorem push_fst (π : Measure (A×B)) {X : A→E} {Y : B→E}
    (hX : Measurable X) (hY : Measurable Y) :
    (π.map (fun z : A×B => (X z.1,Y z.2))).fst = π.fst.map X := by
  have hm : Measurable (fun z : A×B => (X z.1,Y z.2)) :=
    (hX.comp measurable_fst).prodMk (hY.comp measurable_snd)
  unfold Measure.fst
  rw [Measure.map_map measurable_fst hm,Measure.map_map hX measurable_fst]
  rfl

omit [StandardBorelSpace A] [StandardBorelSpace B] [Nonempty A] [Nonempty B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
private theorem push_snd (π : Measure (A×B)) {X : A→E} {Y : B→E}
    (hX : Measurable X) (hY : Measurable Y) :
    (π.map (fun z : A×B => (X z.1,Y z.2))).snd = π.snd.map Y := by
  have hm : Measurable (fun z : A×B => (X z.1,Y z.2)) :=
    (hX.comp measurable_fst).prodMk (hY.comp measurable_snd)
  unfold Measure.snd
  rw [Measure.map_map measurable_snd hm,Measure.map_map hY measurable_snd]
  rfl

set_option maxHeartbeats 1000000 in
/-- The position laws may vary arbitrarily measurably with the parameter
(as they do with the length and history), but are jointly represented
on fixed countably generated seed spaces. The choice is jointly Borel,
has exact marginals, and misses the true infimum by at most η. No
uniform moment bound, continuity, or measurable OT chooser is assumed. -/
theorem exists_joint_near_optimal (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsSeparable μ] [IsSeparable ν]
    {X : S×A→E} {Y : S×B→E} (hXM : Measurable X) (hYM : Measurable Y)
    (hXL : ∀ s, MemLp (fun a => X (s,a)) 2 μ) (hYL : ∀ s, MemLp (fun a => Y (s,a)) 2 ν)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : Kernel S (E×E), IsMarkovKernel K ∧ ∀ s,
      let p := μ.map (fun a => X (s,a))
      let q := ν.map (fun a => Y (s,a))
      (K s).fst = p ∧ (K s).snd = q ∧
        planCost (K s) ≤ primalHalfW2Sq p q+ENNReal.ofReal η := by
  classical
  let p := fun s : S => μ.map (fun a => X (s,a))
  let q := fun s : S => ν.map (fun b => Y (s,b))
  let H := fun s : S => fun z : A×B => (X (s,z.1),Y (s,z.2))
  have hX (s : S) : Measurable (fun a => X (s,a)) := hXM.comp (measurable_const.prodMk measurable_id)
  have hY (s : S) : Measurable (fun b => Y (s,b)) := hYM.comp (measurable_const.prodMk measurable_id)
  have hH (s : S) : Measurable (H s) :=
    ((hX s).comp measurable_fst).prodMk ((hY s).comp measurable_snd)
  have pProb (s : S) : IsProbabilityMeasure (p s) :=
    (Measure.isProbabilityMeasure_map_iff (hX s).aemeasurable).mpr inferInstance
  have qProb (s : S) : IsProbabilityMeasure (q s) :=
    (Measure.isProbabilityMeasure_map_iff (hY s).aemeasurable).mpr inferInstance
  let opt := fun s => primalHalfW2Sq (p s) (q s)
  let M := fun s => Real.sqrt (∫ a, ‖X (s,a)‖^2 ∂μ)+Real.sqrt (∫ b, ‖Y (s,b)‖^2 ∂ν)
  let δ := fun s => min 1 (η/(8*(1+M s)))
  have hM0 (s : S) : 0 ≤ M s := by unfold M; positivity
  have hδ (s : S) : 0 < δ s := lt_min zero_lt_one (div_pos hη (by positivity))
  have hM : Measurable M := by
    have hx : Measurable (fun z : S×A => ‖X z‖^2) := hXM.norm.pow_const (2:ℕ)
    have hy : Measurable (fun z : S×B => ‖Y z‖^2) := hYM.norm.pow_const (2:ℕ)
    have hXint := (hx.stronglyMeasurable.integral_kernel_prod_right' (κ:=Kernel.const S μ)).measurable
    have hYint := (hy.stronglyMeasurable.integral_kernel_prod_right' (κ:=Kernel.const S ν)).measurable
    have hXm : Measurable (fun s : S => ∫ a, ‖X (s,a)‖^2 ∂μ) := by
      simpa only [Kernel.const_apply] using hXint
    have hYm : Measurable (fun s : S => ∫ b, ‖Y (s,b)‖^2 ∂ν) := by
      simpa only [Kernel.const_apply] using hYint
    change Measurable ((Real.sqrt ∘ fun s : S => ∫ a, ‖X (s,a)‖^2 ∂μ) +
      (Real.sqrt ∘ fun s : S => ∫ b, ‖Y (s,b)‖^2 ∂ν))
    exact (Real.continuous_sqrt.measurable.comp hXm).add (Real.continuous_sqrt.measurable.comp hYm)
  have hδM : Measurable δ := by unfold δ; fun_prop
  obtain ⟨pick,idx,hIdx,hGrid⟩ :=
    exists_measurable_realization_grid μ ν hXM hYM hXL hYL hδM hδ
  have hFinite (s : S) : opt s ≠ ⊤ := by
    let π := μ.prod ν
    let A := π.map (H s)
    have hfst : A.fst = p s := by
      unfold A H
      rw [push_fst π (hX s) (hY s),show π.fst = μ by unfold π; simp [Measure.fst_prod]]
    have hsnd : A.snd = q s := by
      unfold A H
      rw [push_snd π (hX s) (hY s),show π.snd = ν by unfold π; simp [Measure.snd_prod]]
    have h := iInf_le (fun γ : {γ : Measure (E×E) // γ.fst = p s ∧ γ.snd = q s} => planCost γ.1)
      ⟨A,hfst,hsnd⟩
    change opt s ≤ planCost A at h
    unfold A H at h
    rw [planCost_map_real μ ν π (by unfold π; simp [Measure.fst_prod])
      (by unfold π; simp [Measure.snd_prod]) (hX s) (hY s) (hXL s) (hYL s)] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hBase (s : S) : ∃ π : ProbabilityMeasure (A×B), (π : Measure (A×B)).fst = μ ∧
      (π : Measure (A×B)).snd = ν ∧
      planCost ((π : Measure (A×B)).map (H s)) ≤ opt s + ENNReal.ofReal (η/2) := by
    have hlt : opt s < opt s + ENNReal.ofReal (η/2) :=
      ENNReal.lt_add_right (hFinite s) (by positivity)
    conv_lhs at hlt => unfold opt primalHalfW2Sq
    obtain ⟨γ,hγ⟩ := iInf_lt_iff.mp hlt
    let : IsProbabilityMeasure (γ : Measure (E×E)) := ⟨by
      rw [← Measure.fst_univ,γ.2.1]; exact (pProb s).measure_univ⟩
    obtain ⟨π,hπX,hπY,hπ⟩ := exists_seed_coupling μ ν (hX s) (hY s) γ γ.2.1 γ.2.2
    let hπP : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ,hπX,measure_univ]⟩
    refine ⟨⟨π,hπP⟩,hπX,hπY,?_⟩
    change planCost (π.map (H s)) ≤ _
    unfold H
    rw [hπ]
    exact hγ.le
  choose π hπ using fun n => hBase (pick n)
  have hStab (s : S) (γ : Measure (A×B)) [IsFiniteMeasure γ]
      (hGX : γ.fst = μ) (hGY : γ.snd = ν) :
      let j := pick (idx s)
      planCost (γ.map (H s)) ≤ planCost (γ.map (H j))+ENNReal.ofReal (η/4) ∧
      planCost (γ.map (H j)) ≤ planCost (γ.map (H s))+ENNReal.ofReal (η/4) := by
    dsimp only
    generalize hj : pick (idx s) = j
    obtain ⟨hx,hy⟩ := hGrid s
    rw [hj] at hx hy
    have h := seed_cost_stability μ ν γ hGX hGY (hXL s) (hXL j) (hYL s) (hYL j) hη.le hx.le hy.le
    obtain ⟨hl,hu⟩ := abs_le.mp h
    let C := ∫ z, halfQuadraticCost (X (s,z.1)) (Y (s,z.2)) ∂γ
    let D := ∫ z, halfQuadraticCost (X (j,z.1)) (Y (j,z.2)) ∂γ
    have hc : 0 ≤ C := integral_nonneg (by intro z; unfold halfQuadraticCost; positivity)
    have hd : 0 ≤ D := integral_nonneg (by intro z; unfold halfQuadraticCost; positivity)
    have hl' : D ≤ C+η/4 := by dsimp only [C,D]; linarith only [hl]
    have hu' : C ≤ D+η/4 := by dsimp only [C,D]; linarith only [hu]
    unfold H
    rw [planCost_map_real μ ν γ hGX hGY (hX s) (hY s) (hXL s) (hYL s),
      planCost_map_real μ ν γ hGX hGY (hX j) (hY j) (hXL j) (hYL j)]
    change ENNReal.ofReal C ≤ ENNReal.ofReal D+ENNReal.ofReal (η/4) ∧
      ENNReal.ofReal D ≤ ENNReal.ofReal C+ENNReal.ofReal (η/4)
    rw [← ENNReal.ofReal_add hc (by positivity),← ENNReal.ofReal_add hd (by positivity)]
    exact ⟨ENNReal.ofReal_le_ofReal hu',ENNReal.ofReal_le_ofReal hl'⟩
  have hOpt (s : S) : opt (pick (idx s)) ≤ opt s+ENNReal.ofReal (η/4) := by
    rw [show opt s = primalHalfW2Sq (p s) (q s) from rfl,primalHalfW2Sq,ENNReal.iInf_add]
    apply le_iInf
    intro γ
    let : IsProbabilityMeasure (γ : Measure (E×E)) := ⟨by
      rw [← Measure.fst_univ,γ.2.1]; exact (pProb s).measure_univ⟩
    obtain ⟨g,hGX,hGY,hγ⟩ := exists_seed_coupling μ ν (hX s) (hY s) γ γ.2.1 γ.2.2
    let : IsProbabilityMeasure g := ⟨by rw [← Measure.fst_univ,hGX,measure_univ]⟩
    let j := pick (idx s)
    have hf : (g.map (H j)).fst = p j := by
      unfold H; rw [push_fst g (hX j) (hY j),hGX]
    have ht : (g.map (H j)).snd = q j := by
      unfold H; rw [push_snd g (hX j) (hY j),hGY]
    have hi := iInf_le (fun γ : {γ : Measure (E×E) // γ.fst = p j ∧ γ.snd = q j} => planCost γ.1)
      ⟨g.map (H j),hf,ht⟩
    have hS := (hStab s g hGX hGY).2
    change planCost (g.map (H j)) ≤ planCost (g.map (H s))+ENNReal.ofReal (η/4) at hS
    change g.map (H s) = γ at hγ
    rw [hγ] at hS
    exact hi.trans hS
  let N : Kernel ℕ (A×B) := ⟨fun n => π n,measurable_of_countable _⟩
  let : IsMarkovKernel N := ⟨fun n => inferInstanceAs (IsProbabilityMeasure (π n : Measure (A×B)))⟩
  let C := N.comap idx hIdx
  let J := (Kernel.deterministic id measurable_id) ×ₖ C
  let F := fun z : S×(A×B) => H z.1 z.2
  have hFM : Measurable F := by unfold F H; fun_prop
  let K := J.map F
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map J hFM
  have hK (s : S) : K s = (π (idx s) : Measure (A×B)).map (H s) := by
    unfold K J
    rw [Kernel.map_apply _ hFM,Kernel.prod_apply,Kernel.deterministic_apply,
      Measure.dirac_prod,Measure.map_map hFM measurable_prodMk_left]
    rfl
  refine ⟨K,inferInstance,?_⟩
  intro s
  obtain ⟨hπX,hπY,hπCost⟩ := hπ (idx s)
  dsimp only
  rw [hK]
  refine ⟨?_,?_,?_⟩
  · unfold H; rw [push_fst _ (hX s) (hY s),hπX]
  · unfold H; rw [push_snd _ (hX s) (hY s),hπY]
  · let j := pick (idx s)
    let π' := (π (idx s) : Measure (A×B))
    have hS := (hStab s π' hπX hπY).1
    change planCost (π'.map (H s)) ≤ planCost (π'.map (H j))+ENNReal.ofReal (η/4) at hS
    have hopt := hOpt s
    change planCost (π'.map (H s)) ≤ opt s+ENNReal.ofReal η
    calc
      _ ≤ planCost (π'.map (H j))+ENNReal.ofReal (η/4) := hS
      _ ≤ (opt j+ENNReal.ofReal (η/2))+ENNReal.ofReal (η/4) := add_le_add hπCost le_rfl
      _ ≤ ((opt s+ENNReal.ofReal (η/4))+ENNReal.ofReal (η/2))+ENNReal.ofReal (η/4) :=
        add_le_add (add_le_add hopt le_rfl) le_rfl
      _ = _ := by
        rw [show ((opt s+ENNReal.ofReal (η/4))+ENNReal.ofReal (η/2))+ENNReal.ofReal (η/4) =
          opt s+(ENNReal.ofReal (η/4)+ENNReal.ofReal (η/2)+ENNReal.ofReal (η/4)) by ac_rfl,
          ← ENNReal.ofReal_add (by positivity : 0 ≤ η/4) (by positivity : 0 ≤ η/2),
          ← ENNReal.ofReal_add (by positivity : 0 ≤ η/4+η/2) (by positivity : 0 ≤ η/4)]
        congr 2
        ring

end
end ColdStartV13.KineticJointTransport

#print axioms ColdStartV13.KineticJointTransport.exists_joint_near_optimal

#assert_standard_axioms ColdStartV13.KineticJointTransport.exists_joint_near_optimal
