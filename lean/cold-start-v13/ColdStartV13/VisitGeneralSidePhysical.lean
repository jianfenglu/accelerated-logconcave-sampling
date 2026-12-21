import ColdStartV13.VisitGeneralMixedSide
import ColdStartV13.VisitParametricRetainedMap
import ColdStartV13.VisitRetainedOUProjection

namespace ColdStartV13.VisitGeneralSidePhysical
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitParametricRetainedMap
open ColdStartV13.VisitGeneralMixedSide
noncomputable section

variable {Side I : Type*} [MeasurableSpace Side] [Fintype I]
local notation "X" => V I
local notation "S" => X×X
local notation "Γ" => stdGaussian X

def rawRead (t : Side×ℝ→ℝ) (q : (Side×ℝ)×(S×X)) : S :=
  retainedRead (t q.1) q.2

theorem rawRead_measurable (t : Side×ℝ→ℝ) (ht : Measurable t) :
    Measurable (rawRead (I:=I) t) :=
  retainedRead_measurable.comp ((ht.comp measurable_fst).prodMk measurable_snd)

def lower (high : Kernel Side S) (t : Side×ℝ→ℝ) : Kernel (Side×ℝ) S :=
  retainingMap ((high.comap Prod.fst measurable_fst).prod (Kernel.const _ Γ)) (rawRead t)

theorem lower_markov (high : Kernel Side S) [IsMarkovKernel high] (t : Side×ℝ→ℝ) (ht : Measurable t) :
    IsMarkovKernel (lower high t) :=
  retainingMap_markov _ (rawRead_measurable t ht)

theorem lower_apply (high : Kernel Side S) [IsMarkovKernel high] (t : Side×ℝ→ℝ) (ht : Measurable t)
    (q : Side×ℝ) : lower high t q=retainedLower (high q.1) (t q) := by
  dsimp only [lower]
  rw [retainingMap_apply _ (rawRead_measurable t ht),Kernel.prod_apply,Kernel.const_apply,Kernel.comap_apply]
  rfl

/-- All sides use their own true high law and the genuine attenuated
lower observation, while the projected mixed term is averaged jointly. -/
theorem actual_side_clock (ν : Measure Side) [IsProbabilityMeasure ν]
    (ρ : Measure ℝ) [SFinite ρ] (high : Kernel Side S) [IsMarkovKernel high]
    (t : Side×ℝ→ℝ) (ht : Measurable t)
    (F G : Side→ℝ) (hF : Integrable F ν) (hG : Integrable G ν)
    (hF₀ : ∀ᵐ s ∂ν,0≤F s) (hG₀ : ∀ᵐ s ∂ν,0≤G s)
    (z4 : Side×S→ℝ) (hz₀ : ∀ q,0≤z4 q)
    (hzI : Integrable z4 (ν ⊗ₘ high))
    (φ : (Side×ℝ)×S→ℝ) (hφ : Measurable φ)
    {C ε M : ℝ} (hC : 0≤C) (hε : 0≤ε) (hM : 0<M)
    (hZ : (∫ q,z4 q ∂ν ⊗ₘ high)≤M) :
    let e := fun q : Side×ℝ => ∫ y,φ (q,y) ∂retainedLower (high q.1) (t q)
    let Z := fun s : Side => ∫ x,z4 (s,x) ∂high s
    (∀ᵐ s ∂ν, Integrable (fun p=>e (s,p)) ρ ∧
      (∫ p,|e (s,p)| ∂ρ)≤C*√(F s)*√(G s+ε*(1+Z s/M))) →
    Integrable e (ν.prod ρ) ∧ Integrable (fun p=>∫ s,e (s,p) ∂ν) ρ ∧
      (∫ p, |∫ s,e (s,p) ∂ν| ∂ρ)≤(2*C)*√(∫ s,F s ∂ν)*√((∫ s,G s ∂ν)+ε) := by
  let : IsMarkovKernel (lower high t) := lower_markov high t ht
  have h := manuscript_side_actual_kernel ν ρ high (lower high t) F G hF hG hF₀ hG₀
    z4 hz₀ hzI φ hφ hC hε hM hZ
  simpa only [lower_apply high t ht] using h

#print axioms lower_apply
#print axioms actual_side_clock
end
end ColdStartV13.VisitGeneralSidePhysical
