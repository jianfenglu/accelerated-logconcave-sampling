import ColdStartV13.VisitDriverMeasurable
import ColdStartV13.VisitScheduledLocalCertificate

/-! The unconditioned first-leaf decoder reads exactly its root Gaussian,
its finite array of path Gaussians, and its addressed reference/shift
Gaussians. This is an exact joint law on the independent vector tape.
It transfers prospective product-tape fit certificates without changing
their error or moment constants. -/
namespace ColdStartV13.VisitDecoderTapeLaw
open MeasureTheory ProbabilityTheory WithLp GaussianConvolution
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitController
open ColdStartV13.VisitControllerMeasurable ColdStartV13.VisitDriverMeasurable
open ColdStartV13.VisitDriverReadout ColdStartV13.VisitScheduledDriver
open ColdStartV13.VisitDriverTape ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitProjectionCache ColdStartV13.VisitDecoderArithmeticCore
open ColdStartV13.VisitRMS ColdStartV13.VisitPathMetric
open ColdStartV13.VisitScheduledLocalCertificate ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianPosterior
open scoped ProbabilityTheory ENNReal

noncomputable section
variable {p k d : ℕ}

inductive DecoderLabel (p k : ℕ)
  | root
  | ray (j : Fin k)
  | visit (path : List (Edge p)) (role : NoiseRole)

abbrev DecoderTape (p k d : ℕ) := DecoderLabel p k→Space d

def decoderTapeLaw (p k d : ℕ) : Measure (DecoderTape p k d) :=
  Measure.infinitePi fun _ : DecoderLabel p k => stdGaussian (Space d)

instance (p k d : ℕ) : IsProbabilityMeasure (decoderTapeLaw p k d) := by
  unfold decoderTapeLaw
  infer_instance

def decoderTag : DecoderLabel p k→VectorTag p
  | .root => .decoderRoot
  | .ray i => .decoderBase i.val
  | .visit a r => .decoderVisit a r

theorem decoderTag_injective (p k : ℕ) :
    Function.Injective (decoderTag (p:=p) (k:=k)) := by
  intro a b h
  cases a <;> cases b <;> simp only [decoderTag,VectorTag.decoderBase.injEq,
    VectorTag.decoderVisit.injEq,reduceCtorEq] at h
  · rfl
  · congr
    exact Fin.ext h
  · rcases h with ⟨rfl,rfl⟩
    rfl

def decoderCoordinate (a : Σ _ : DecoderLabel p k, Fin d) : Address d :=
  .inr (⟨p,decoderTag a.1⟩,a.2)

theorem decoderCoordinate_injective (p k d : ℕ) :
    Function.Injective (decoderCoordinate (p:=p) (k:=k) (d:=d)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hh := Sum.inr.inj h
  have ht : decoderTag a=decoderTag b :=
    eq_of_heq ((Sigma.mk.inj_iff (β:=fun p => VectorTag p)).mp (congrArg Prod.fst hh)).2
  have hi : i=j := congrArg Prod.snd hh
  cases decoderTag_injective p k ht
  cases hi
  rfl

def readDecoderTape (ω : Realization d) : DecoderTape p k d :=
  fun a => toLp 2 (readVector ω (decoderTag a))

theorem readDecoderTape_law (p k d : ℕ) :
    MeasurePreserving (readDecoderTape (p:=p) (k:=k) (d:=d)) (baseMeasure d) (decoderTapeLaw p k d) := by
  let c : Realization d → ((Σ _ : DecoderLabel p k,Fin d) → ℝ) := fun u i => u (decoderCoordinate i)
  let curry := MeasurableEquiv.piCurry (fun (_ : DecoderLabel p k) (_ : Fin d) => ℝ)
  let pack : (DecoderLabel p k → (Fin d→ℝ)) → DecoderTape p k d := fun u i => toLp 2 (u i)
  have ht : Measurable (toLp 2 : Vec d→Space d) := WithLp.measurable_toLp 2 (Vec d)
  have hc : Measurable c := Measurable.of_eval (fun i => measurable_pi_apply (decoderCoordinate i))
  have hp : Measurable pack := Measurable.of_eval (fun i => ht.comp (measurable_pi_apply i))
  have h₁ : (baseMeasure d).map c =
      Measure.infinitePi (fun _ : (Σ _ : DecoderLabel p k,Fin d) => gaussianReal 0 1) :=
    Measure.map_infinitePi_infinitePi_of_inj (decoderCoordinate_injective p k d)
  have h₂ : (Measure.infinitePi (fun _ : (Σ _ : DecoderLabel p k,Fin d) => gaussianReal 0 1)).map curry =
      Measure.infinitePi (fun _ : DecoderLabel p k => Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_piCurry (fun (_ : DecoderLabel p k) (_ : Fin d) => gaussianReal 0 1))
  have h₃ : (Measure.infinitePi (fun _ : DecoderLabel p k => Measure.pi (fun _ : Fin d => gaussianReal 0 1))).map pack =
      decoderTapeLaw p k d := by
    change (Measure.infinitePi _).map (fun u (i : DecoderLabel p k) => toLp 2 (u i)) = _
    rw [Measure.infinitePi_map_pi _ (fun _ => ht)]
    simp only [map_pi_eq_stdGaussian,decoderTapeLaw]
  refine ⟨hp.comp (curry.measurable.comp hc),?_⟩
  change (baseMeasure d).map (pack ∘ (curry ∘ c)) = _
  rw [← Measure.map_map hp (curry.measurable.comp hc),← Measure.map_map curry.measurable hc,h₁,h₂,h₃]

def rayRows (p k d : ℕ) : List (DecoderTape p k d→Vec d) :=
  List.ofFn fun i : Fin k => fun ω => (ω (.ray i)).ofLp

theorem rayRows_measurable (p k d : ℕ) : Rows (rayRows p k d) := by
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  exact (WithLp.measurable_ofLp 2 (Vec d)).comp (measurable_pi_apply _)

def tapeLeaf (q L : ℝ) (g : Vec d→Vec d) (x : Space d) (ω : DecoderTape p k d) : Space d :=
  let rows := (rayRows p k d).map fun f => f ω
  let noise := fun a r => (ω (.visit a r)).ofLp
  toLp 2 ((decodeTraverse q L k x.ofLp (ω .root).ofLp g
    (cacheNoise ((initialDecoderPaths p k).zip rows) noise)).output.getD 0)

theorem tapeLeaf_measurable (q L : ℝ) {g : Vec d→Vec d} (hg : Measurable g) (x : Space d) :
    Measurable (tapeLeaf (p:=p) (k:=k) q L g x) := by
  have hZ : Measurable (fun ω : DecoderTape p k d => (ω .root).ofLp) :=
    (WithLp.measurable_ofLp 2 (Vec d)).comp (measurable_pi_apply _)
  have hf (a : List (Edge p)) (r : NoiseRole) :
      Measurable (fun ω : DecoderTape p k d => (ω (.visit a r)).ofLp) :=
    (WithLp.measurable_ofLp 2 (Vec d)).comp (measurable_pi_apply _)
  have hn := cache_noise_measurable (initialDecoderPaths p k) (rayRows p k d) (rayRows_measurable p k d) hf
  exact (WithLp.measurable_toLp 2 (Vec d)).comp
    (decodeTraverse_measurable q L k hg (measurable_const (a:=x.ofLp)) hZ hn)

theorem bareLeaf_eq_tapeLeaf (q L : ℝ) (g : Vec d→Vec d) (x : Space d) (ω : Realization d) :
    bareLeaf (p:=p) q L k g x ω=tapeLeaf q L g x (readDecoderTape (p:=p) (k:=k) ω) := by
  have hb : (decoderFrame k ((source ω).finish p)).base =
      (rayRows p k d).map fun f => f (readDecoderTape (p:=p) (k:=k) ω) := by
    unfold rayRows
    rw [List.map_ofFn]
    rfl
  have hz : (decoderFrame k ((source ω).finish p)).root =
      ((readDecoderTape (p:=p) (k:=k) ω) .root).ofLp := rfl
  have hn : (decoderFrame k ((source ω).finish p)).fresh =
      fun a r => ((readDecoderTape (p:=p) (k:=k) ω) (.visit a r)).ofLp := rfl
  simp only [bareLeaf,tapeLeaf,hb,hz,hn]

theorem actual_leaf_law (q L : ℝ) {g : Vec d→Vec d} (hg : Measurable g) (x : Space d) :
    (baseMeasure d).map (bareLeaf (p:=p) q L k g x)=
      (decoderTapeLaw p k d).map (tapeLeaf q L g x) := by
  have h := readDecoderTape_law p k d
  rw [show bareLeaf (p:=p) q L k g x=tapeLeaf q L g x ∘ readDecoderTape from
      funext fun ω => bareLeaf_eq_tapeLeaf q L g x ω,
    ← Measure.map_map (tapeLeaf_measurable q L hg x) h.measurable,h.map_eq]

/-- Pull an analytic first-leaf fit proved on the product vector tape back to
exactly the original executable tape. All fit and moment constants are
unchanged; no bound on the fit is assumed by the transport itself beyond
the named hypotheses. -/
def actual_decoder_certificate_of_tape {F : Space d→ℝ}
    (hπ : IsProbabilityMeasure (gibbs F)) (q e L : ℝ) (K H : ℕ)
    {g : Vec d→Vec d} (x : Space d)
    {C : DecoderTape p k d→Space d} (hC : Measurable C) (hCL : MemLp C 2 (decoderTapeLaw p k d))
    (hEth : MemLp (fun z => tapeLeaf q L g x z-C z) 2 (decoderTapeLaw p k d))
    {r : ℝ} {m : ℕ} {η : ℕ→ℝ} (hr : 0<r) (hrq : r≤q^(K-2))
    (hm : 4*(m+4)≤K) (hH : H≤K) (hη₀ : ∀ j<H, 0≤η j) (hη : ∀ j<H, η j≤e^8)
    (hErr : rms (decoderTapeLaw p k d) (fun z => tapeLeaf q L g x z-C z)≤
      e^3*(1+Real.sqrt (d:ℝ)+‖x‖))
    (hM : (∫ z, ‖C z‖^2 ∂decoderTapeLaw p k d)≤((q^m)⁻¹*(1+Real.sqrt (d:ℝ)+‖x‖))^2)
    (hPath : letI := hπ
      distance (posteriorKernel (gibbs F) r ∘ₘ (decoderTapeLaw p k d).map C)
        (posterior (gibbs F) 1 x)≤ENNReal.ofReal (∑ i∈Finset.range H, η i)) :
    ActualDecoderCertificate (p:=p) q e L K H k g hπ x := by
  let R := readDecoderTape (p:=p) (k:=k) (d:=d)
  have hR : MeasurePreserving R (baseMeasure d) (decoderTapeLaw p k d) := readDecoderTape_law p k d
  let a := tapeLeaf (p:=p) (k:=k) q L g x
  let D := fun z => a z-C z
  have heq : (fun ω => bareLeaf (p:=p) q L k g x ω-(C ∘ R) ω)=D ∘ R :=
    funext fun ω => congrArg (fun v => v-C (R ω)) (bareLeaf_eq_tapeLeaf q L g x ω)
  refine ⟨C ∘ R,r,m,η,hC.comp hR.measurable,hCL.comp_measurePreserving hR,
    ?_,hr,hrq,hm,hH,hη₀,hη,?_,?_,?_⟩
  · rw [heq]
    exact hEth.comp_measurePreserving hR
  · rw [heq,rms,eLpNorm_comp_measurePreserving hEth.aestronglyMeasurable hR]
    exact hErr
  · have hl : AEStronglyMeasurable (fun z => ‖C z‖^2)
        ((baseMeasure d).map R) := (hC.norm.pow_const 2).aestronglyMeasurable
    change (∫ ω, ‖C (R ω)‖^2 ∂baseMeasure d)≤_
    rw [← integral_map hR.aemeasurable hl,hR.map_eq]
    exact hM
  · let : IsProbabilityMeasure (gibbs F) := hπ
    rw [← Measure.map_map hC hR.measurable,hR.map_eq]
    exact hPath

end
end ColdStartV13.VisitDecoderTapeLaw

#print axioms ColdStartV13.VisitDecoderTapeLaw.readDecoderTape_law
#print axioms ColdStartV13.VisitDecoderTapeLaw.actual_leaf_law
#print axioms ColdStartV13.VisitDecoderTapeLaw.actual_decoder_certificate_of_tape
