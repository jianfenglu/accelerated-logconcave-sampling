import ColdStartV13.V0903TimeSplitPayment
import ColdStartV13.V0903TimeNativeRows
import ColdStartV13.V0903TimePhysicalKL
import ColdStartV13.VisitTerminalOriginalPhaseVectors
import ColdStartV13.ComparisonMomentStep

namespace ColdStartV13.V0903TimeNativeLog
open MeasureTheory ProbabilityTheory Real ContinuousLinearMap
open RelativeDeBruijn (densityLaw logRatio)
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalPaddedFrame (act ncol)
open VisitTerminalOriginalPhaseVectors (momentum)
open VisitSubarrayCoordinates (spareCompletion)
open VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open VisitFiniteGaussianProjection (TameRatio)
open VisitPostChartFourthTransport (fourth)
open ExponentialSquareMoment (HasMoment)
open V0903TimePhysicalKL (tapeReads fullRead)
open scoped ENNReal
noncomputable section
variable {d m:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Z" => (S×X)×X
local notation "A" => (X×X)×X
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]

/-- Raw marked time current, with the old weighted array marks replacing
the two moving rows only *inside the tested integral*. -/
def current (η:ℝ→Fin m→ℝ) (i:Fin m) (s β:ℝ) (V:S→S) (f:S→ℝ) (z:Z) : A :=
  fullRead (η s) i β ((V z.1.1,0),0)+
    ((0,momentum f (deriv (fun t=>ncol (η t) i) s) z.1.1),
      momentum f (β • deriv (fun t=>act (η t)) s) z.1.1)

/-- Either the full retained physical log or its actual shear projection
has exactly this paired current. Velocities, moving marks, expectation
and relative scores are all on the same original padded source. -/
theorem actual (μ:Measure S) [IsProbabilityMeasure μ] (mom:HasMoment μ) (f:S→ℝ)
    (old:μ=densityLaw (vol d (m+1)) f) (cf:ContDiff ℝ 2 f) (pf:∀z,0<f z) (tf:TameRatio f 1) (f4:fourth μ f≠⊤)
    (V:S→S) (cv:Continuous V) {N:ℝ} (_n₀:0≤N) (vbd:∀z,‖V z‖≤N*(1+‖z‖))
    (η:ℝ→Fin m→ℝ) (i:Fin m) (s β:ℝ) (hη:ContDiffAt ℝ 1 η s)
    (hc:ContDiffAt ℝ 1 (fun t=>spareCompletion (η t)) s) (mass:∑j,(η s j)^2<1)
    (D:A→L[ℝ]E) (ν:Measure E) (gm:HasGaussianMass ν) (p q j:E→ℝ)
    (cp:Continuous p) (cj:Continuous j) (tq:TameRatio q 1) (cq:ContDiff ℝ 2 (log ∘ q))
    (lcp:ContDiff ℝ 2 (log ∘ p)) {C:ℝ} (hC:0≤C) (r:ℕ) (score:∀x,‖fderiv ℝ (log ∘ p) x‖≤C*(1+‖x‖)^r)
    {l u a b H:ℝ} (hl:0<l) (hu:0<u) (ha:0<a) (hb:0<b) (hH:0≤H)
    (env:∀x,l*exp (-b*‖x‖^2)≤p x ∧ p x≤u*exp (-a*‖x‖^2) ∧ ‖j x‖≤H*exp (-a*‖x‖^2)) :
    let P := (μ.prod (stdGaussian X)).prod (stdGaussian X)
    let T := fun t=>fullRead (d:=d) (η t) i β
    P.map (D ∘ T s)=densityLaw ν p →
    tapeReads ν j P (fun t=>D.comp (T t)) V s →
    MemLp (current η i s β V f) 2 P ∧
    (∫x,j x*logRatio p q x ∂ν)=(∫z,fderiv ℝ (logRatio p q) (D (T s z)) (D (current η i s β V f z)) ∂P) := by
  intro P T hp weak
  let γ := stdGaussian X
  have id₂ : MemLp (id:S→S) 2 μ := (VisitTerminalRowMarkMoments.idFour mom).mono_exponent (by norm_num)
  have vm : MemLp V 2 μ := by
    have c := (((memLp_const (μ:=μ) (1:ℝ) (p:=2)).add id₂.norm).const_mul N)
    exact c.mono' cv.aestronglyMeasurable (ae_of_all _ vbd)
  have pom := ComparisonMomentStep.prod_hasMoment
    (ComparisonMomentStep.prod_hasMoment mom (ComparisonMomentStep.std_hasMoment (E:=X))) (ComparisonMomentStep.std_hasMoment (E:=X))
  have idP : MemLp (id:Z→Z) 2 P := (VisitTerminalRowMarkMoments.idFour pom).mono_exponent (by norm_num)
  let vr := (inl ℝ (S×X) X).comp (inl ℝ S X)
  let U := fun z:Z=>T s ((V z.1.1,0),0)
  let B := fun z:Z=>deriv T s z
  let dn := deriv (fun t=>ncol (η t) i) s
  let de := β • deriv (fun t=>act (η t)) s
  let G := fun z:Z=>(((0:X),momentum f dn z.1.1),momentum f de z.1.1)
  have u₂ : MemLp U 2 P := (vm.comp_fst γ |>.comp_fst γ).continuousLinearMap_comp ((T s).comp vr)
  have b₂ : MemLp B 2 P := idP.continuousLinearMap_comp (deriv T s)
  have hzJ : LipschitzWith 0 (gradient (fun _:X=>(0:ℝ))) := by simp [gradient_fun_const,LipschitzWith]
  have marks := (VisitTerminalOriginalPhaseVectors.actual μ mom f cf pf f4 _ hzJ).1
  let nι := (inl ℝ (X×X) X).comp (inr ℝ X X)
  let oι := inr ℝ (X×X) X
  have n₂ := (((marks dn).2.mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).comp_fst γ |>.comp_fst γ).continuousLinearMap_comp nι
  have o₂ := (((marks de).2.mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).comp_fst γ |>.comp_fst γ).continuousLinearMap_comp oι
  have g₂ : MemLp G 2 P := (n₂.add o₂).ae_eq (ae_of_all _ fun z=>by simp [G,nι,oι])
  have mU : Measurable U := ((T s).comp vr).continuous.measurable.comp ((cv.measurable.comp measurable_fst).comp measurable_fst)
  have mG : Measurable G := (measurable_const.prodMk (((marks dn).1.measurable.comp measurable_fst).comp measurable_fst)).prodMk
    (((marks de).1.measurable.comp measurable_fst).comp measurable_fst)
  have hDT : deriv (fun t=>D.comp (T t)) s=D.comp (deriv T s) := by
    obtain ⟨cT,_⟩ := V0903TimePhysicalKL.reads_smooth (d:=d) η i β s hη hc
    simpa only [zero_comp,zero_add] using ((hasDerivAt_const s D).clm_comp
      (cT.differentiableAt one_ne_zero).hasDerivAt).deriv
  refine ⟨u₂.add g₂,?_⟩
  apply V0903TimeSplitPayment.actual ν gm P (T s) U B G (T s).continuous.measurable u₂ b₂ g₂ mU
    (deriv T s).continuous.measurable mG D p q j cp cj hp tq cq lcp hC r score hl hu ha hb hH env
  · intro φ cφ K hK bd
    simpa only [hDT,comp_apply,map_add,U,B] using weak φ cφ K hK bd
  · exact fun φ cφ K bd=>V0903TimeNativeRows.original μ f old cf pf tf η i s β hη hc mass φ cφ K bd

end
end ColdStartV13.V0903TimeNativeLog
#assert_standard_axioms ColdStartV13.V0903TimeNativeLog.actual
