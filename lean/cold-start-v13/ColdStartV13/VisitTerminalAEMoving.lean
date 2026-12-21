import ColdStartV13.VisitTerminalAEInterval
import ColdStartV13.VisitCoefficientCompactMotion
/-! RMS endpoint under the actual source array, allowing a finite-second-moment
velocity and an unbounded physical residual. Each test is genuinely under its
own coefficient law; no flow map or higher moment is a hypothesis. -/
namespace ColdStartV13.VisitTerminalAEMoving
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientTransportEnergy ColdStartV13.VisitCoefficientTruncation
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientCompactMotion
open AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff
open scoped Topology
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

set_option maxHeartbeats 1500000 in
theorem unbounded_endpoint (μ : Measure X) [IsProbabilityMeasure μ] {β a b : ℝ}
    (hb : 0<β) (hβ : β^2<1) (hab : a≤b) (e h : ℝ→Fin m→ℝ)
    {J : Set ℝ} (hc : IsCompact J) (hJ : ∀ t∈Icc a b,J∈𝓝 t)
    (he : ∀ s∈J,∀ k,HasDerivAt (fun r => e r k) (h s k) s)
    (hh : ∀ k,ContinuousOn (fun s=>h s k) J) (hlen : ∀ s∈J,(∑ k,e s k^2)=β^2)
    (E D : ℝ→Y→ℝ) (hd : ∀ s∈J,∀ y,HasDerivAt (fun r=>E r y) (D s y) s)
    (hE : ∀ s∈J,ContDiff ℝ 1 (E s))
    (hjE : ContinuousOn (fun x : ℝ×Y=>E x.1 x.2) (J ×ˢ univ))
    (hjD : ContinuousOn (fun x : ℝ×Y=>D x.1 x.2) (J ×ˢ univ)) :
    let law := fun s=>(sourceRetainedJoint μ (axis β (e s)) β).fst
    let w := fun s=>velocity μ β (e s) (h s)
    let M := fun s y=>D s y+fderiv ℝ (E s) y (w s y)
    ∀ (K V : ℝ→ℝ), IntegrableOn K (Ioc a b) → IntegrableOn V (Ioc a b) →
    Integrable (fun y=>(E a y)^2) (law a) →
    (∀ᵐ s ∂volume.restrict (Ioc a b),Integrable (fun y=>(M s y)^2) (law s) ∧ (∫ y,(M s y)^2 ∂law s)≤K s) →
    (∀ s∈Icc a b,Integrable (fun y=>‖w s y‖^2) (law s) ∧ (∫ y,‖w s y‖^2 ∂law s)≤V s) →
    Integrable (fun y=>(E b y)^2) (law b) ∧
      (∫ y,(E b y)^2 ∂law b)≤2*(∫ y,(E a y)^2 ∂law a)+4*(b-a)*(∫ t in Ioc a b,K t) := by
  intro law w M K V hiK hiV hiA hm hv
  have hJ' (t : ℝ) (ht : t∈Icc a b) : t∈J := mem_of_mem_nhds (hJ t ht)
  have ha := hJ' a ⟨le_rfl,hab⟩
  have hbt := hJ' b ⟨hab,le_rfl⟩
  obtain ⟨κ,hκ,hκb⟩ := radialSmoothCutoff_fderiv_bound (E:=Y)
  apply recover_energy (law b) (E b) (hE b hbt).continuous.measurable
    (2*(∫ y,(E a y)^2 ∂law a)+4*(b-a)*(∫ t in Ioc a b,K t))
    (4*(b-a)*κ^2*(∫ t in Ioc a b,V t))
  intro i n
  let f := fun s=>cut i n (E s)
  let g := fun s y=>cutD i n E D s y+fderiv ℝ (f s) y (w s y)
  let P := fun s=>∫ y,(f s y)^2 ∂law s
  let c := 2*((κ/rad n)*rad i)^2
  have hc0 : 0≤c := by dsimp only [c];positivity
  let cost := fun s=>2*K s+c*V s
  have hiCost : IntegrableOn cost (Ioc a b) := (hiK.const_mul 2).add (hiV.const_mul c)
  have hclip : ContDiff ℝ 1 (clip i) := by unfold clip;fun_prop
  have hf (s : ℝ) (hs : s∈J) : ContDiff ℝ 1 (f s) :=
    ((radialSmoothCutoff_contDiff (E:=Y) (rad_pos n)).of_le (by simp)).mul (hclip.comp (hE s hs))
  have hsupp (s : ℝ) : HasCompactSupport (f s) :=
    (radialSmoothCutoff_hasCompactSupport (E:=Y) (rad_pos n)).mul_right
  have htime (s : ℝ) (hs : s∈J) (y : Y) :
      HasDerivAt (fun r=>f r y) (cutD i n E D s y) s := by
    have h' := (((clip_deriv i (E s y)).comp s (hd s hs y)).const_mul (radialSmoothCutoff (rad n) y))
    exact h'
  have hval (s : ℝ) (hs : s∈Icc a b) (y : Y) : (g s y)^2≤2*(M s y)^2+c*‖w s y‖^2 := by
    have h := cut_energy i n E s y (w s y) (D s y) (hd s (hJ' _ hs) y)
      ((hE s (hJ' _ hs)).differentiable one_ne_zero y) κ (hκb _ (rad_pos n) y)
    change (deriv (fun r=>f r y) s+_)^2≤_ at h
    rw [(htime s (hJ' _ hs) y).deriv] at h
    exact h
  have hgc (s : ℝ) (hs : s∈Icc a b) : Continuous (g s) := by
    have hD : Continuous (D s) := fixed_law_slice (F:=fun x : ℝ×Y=>D x.1 x.2) (hJ' s hs) hjD
    have hw := (ColdStartV13.VisitCoefficientScoreMotion.velocity_C2 (d:=d) μ hβ (e s) (h s)).continuous
    have hd' : Continuous (cutD i n E D s) := (radialSmoothCutoff_contDiff (E:=Y) (rad_pos n)).continuous.mul
      ((Real.continuous_cos.comp ((hE s (hJ' _ hs)).continuous.div_const _)).mul hD)
    exact hd'.add (((hf s (hJ' _ hs)).continuous_fderiv (by norm_num)).clm_apply hw)
  have hpt (s : ℝ) (hs : s∈Icc a b) (hms : Integrable (fun y=>(M s y)^2) (law s) ∧ (∫ y,(M s y)^2 ∂law s)≤K s) :
      MemLp (g s) 2 (law s) ∧ (∫ y,(g s y)^2 ∂law s)≤cost s := by
    obtain ⟨hmi,hmb⟩ := hms
    obtain ⟨hvi,hvb⟩ := hv s hs
    have hmaj : Integrable (fun y=>2*(M s y)^2+c*‖w s y‖^2) (law s) :=
      (hmi.const_mul 2).add (hvi.const_mul c)
    have hgi := hmaj.mono' ((hgc s hs).pow 2).aestronglyMeasurable
      (ae_of_all _ (fun y=>(Real.norm_of_nonneg (sq_nonneg _)).le.trans (hval s hs y)))
    refine ⟨(memLp_two_iff_integrable_sq (hgc s hs).aestronglyMeasurable).mpr hgi,
      (integral_mono hgi hmaj (hval s hs)).trans ?_⟩
    rw [integral_add (hmi.const_mul 2) (hvi.const_mul c),integral_const_mul,integral_const_mul]
    exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left hvb hc0)
  have hderiv (t : ℝ) (ht : t∈Icc a b) :
      HasDerivAt P (2*∫ y,f t y*g t y ∂law t) t :=
    compact_deriv μ hb hβ e h (hJ _ ht) hc he hh hlen E D hd hE hjE hjD i n
  have hfin := ColdStartV13.VisitTerminalAEInterval.endpoint P cost hab
    (fun _ _ => integral_nonneg (fun y=>sq_nonneg _)) hiCost (by
      intro δ hδ t ht
      have hp : 0<P t+δ := add_pos_of_nonneg_of_pos (integral_nonneg (fun _=>sq_nonneg _)) hδ
      exact (((hderiv t ht).add_const δ).sqrt hp.ne').differentiableAt) (by
      intro δ hδ
      filter_upwards [hm,ae_restrict_mem measurableSet_Ioc (μ:=volume)] with t hmt hmem
      have ht : t∈Icc a b := ⟨hmem.1.le,hmem.2⟩
      exact (rms_speed (law t) (f t) (g t) ((hf t (hJ' _ ht)).continuous.memLp_of_hasCompactSupport (hsupp t))
        (hpt t ht hmt).1 P hδ rfl (hderiv t ht)).trans (hpt t ht hmt).2)
  have hfa : Integrable (fun y=>(f a y)^2) (law a) :=
    (memLp_two_iff_integrable_sq (hf a ha).continuous.aestronglyMeasurable).mp
    ((hf a ha).continuous.memLp_of_hasCompactSupport (hsupp a))
  have hac : P a≤∫ y,(E a y)^2 ∂law a := by
    apply integral_mono hfa hiA
    intro y
    have ht := radialSmoothCutoff_mem_Icc (rad n) y
    have hz : |f a y|≤|E a y| := by
      change |_ * _|≤_
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (clip_bounds i _).2
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hi : (∫ t in Ioc a b,cost t)=2*(∫ t in Ioc a b,K t)+c*(∫ t in Ioc a b,V t) := by
    change (∫ t in Ioc a b,2*K t+c*V t)=_
    rw [integral_add (hiK.const_mul 2) (hiV.const_mul c),integral_const_mul,integral_const_mul]
  rw [hi] at hfin
  refine hfin.trans ?_
  change 2*P a+2*(b-a)*(2*_+c*_ )≤_
  calc
    _ ≤ 2*(∫ y,(E a y)^2 ∂law a)+2*(b-a)*(2*(∫ t in Ioc a b,K t)+c*(∫ t in Ioc a b,V t)) := by linarith
    _ = _ := by dsimp only [c];ring
end
end ColdStartV13.VisitTerminalAEMoving
#print axioms ColdStartV13.VisitTerminalAEMoving.unbounded_endpoint

