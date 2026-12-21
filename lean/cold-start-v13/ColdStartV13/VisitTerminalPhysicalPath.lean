import ColdStartV13.VisitTerminalOneCoefficient
import ColdStartV13.VisitCoefficientPathDomain
import ColdStartV13.VisitCoefficientScheduledBank
namespace ColdStartV13.VisitTerminalPhysicalPath
open MeasureTheory InformationTheory ProbabilityTheory Set Filter Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientScheduledBank
open ColdStartV13.VisitCoefficientPathDomain ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientMaterialLaw
open scoped Topology ENNReal
noncomputable section
variable {n H d : ℕ}
abbrev dir (ζ : Reduction n H) := direction n H ζ
abbrev amp (ζ : Reduction n H) (s : ℝ) := amplitude (normFactor n H ζ) s
def start (ζ : Reduction n H) (j : Fin (size n H)) := atReduction ζ j ⟨0,by simp⟩
theorem stop_eq (ζ : Reduction n H) (j : Fin (size n H)) : atReduction ζ j ⟨1,by simp⟩=ζ := by
  funext k
  by_cases h : k=j <;> simp [atReduction,h]

def Path {m : ℕ} (p a b : ℝ) (v₀ v₁ : Fin m→ℝ) (b₀ b₁ : ℝ) (e h : ℝ→Fin (m+1)→ℝ) : Prop :=
  ∃J : Set ℝ, IsCompact J ∧ (∀t∈Icc a b,J∈𝓝 t) ∧
    (∀s∈J,∀k,HasDerivAt (fun r=>e r k) (h s k) s) ∧ (∀k,ContinuousOn (fun t=>h t k) J) ∧
    (∀t∈J,(∑k,e t k^2)=(precisionGain p)^2) ∧
    e a=coeff v₀ b₀ (√(spareVariance (b₀^2) p)) ∧ e b=coeff v₁ b₁ (√(spareVariance (b₁^2) p))

theorem bound {p : ℝ} (hp : 10≤p) : 1/2≤(gain p)^2 := by
  rw [gain,Real.sq_sqrt (by positivity)]
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

theorem local_path (hn : 1≤n) (ζ : Reduction n H) (j : Fin (size n H)) {p s : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    Path p 0 1 (dir (start ζ j)) (dir ζ) (amp (start ζ j) s) (amp ζ s)
      (fun r=>full (gain p) (localRetained ζ j s r))
      (fun r=>tangent (gain p) (localRetained ζ j s r) (localDirection ζ j s)) := by
  obtain ⟨J,hJ,hS,hd,hc,hnorm⟩ := local_box hn ζ j hs (bound hp)
  refine ⟨J,hJ,hS,hd,hc,hnorm,?_,?_⟩
  · dsimp only
    rw [show localRetained ζ j s 0=retained n H (start ζ j) s from local_is_reduction ζ j ⟨0,by simp⟩ s]
    exact (physical_vector hn (start ζ j) hs hp).symm
  · dsimp only
    rw [show localRetained ζ j s 1=retained n H ζ s from
      (local_is_reduction ζ j ⟨1,by simp⟩ s).trans (congrArg (fun z=>retained n H z s) (stop_eq ζ j))]
    exact (physical_vector hn ζ hs hp).symm

theorem initial_path (hn : 1≤n) (ζ : Reduction n H) {p s : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    Path p 0 s (dir ζ) (dir ζ) (amp ζ 0) (amp ζ s)
      (fun r=>full (gain p) (retained n H ζ r))
      (fun r=>tangent (gain p) (retained n H ζ r) (bare n H ζ)) := by
  obtain ⟨J,hJ,hS,hd,hc,hnorm⟩ := initial_box hn ζ hs (bound hp)
  exact ⟨J,hJ,hS,hd,hc,hnorm,(physical_vector hn ζ ⟨le_rfl,by norm_num⟩ hp).symm,
    (physical_vector hn ζ hs hp).symm⟩

theorem start_amp_zero (ζ : Reduction n H) : amp ζ 0=0 := by norm_num [amp,amplitude,clippedLength]
end
end ColdStartV13.VisitTerminalPhysicalPath
#print axioms ColdStartV13.VisitTerminalPhysicalPath.local_path
#print axioms ColdStartV13.VisitTerminalPhysicalPath.initial_path
