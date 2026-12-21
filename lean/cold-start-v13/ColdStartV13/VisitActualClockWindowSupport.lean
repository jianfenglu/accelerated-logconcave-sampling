import ColdStartV13.VisitPositionClockMarker

namespace ColdStartV13.VisitActualClockWindowSupport
open Set MeasureTheory ProbabilityTheory Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitDerivativeBump (bumpLaw bumpLaw_supported)
noncomputable section

def clipPrecision (a p : ℝ) : ℝ := max a (min (a+1) p)

theorem clipPrecision_mem (a p : ℝ) : clipPrecision a p ∈ Icc a (a+1) :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clipPrecision_eq {a p : ℝ} (hp : p ∈ Icc a (a+1)) : clipPrecision a p = p := by
  unfold clipPrecision
  rw [min_eq_right hp.2,max_eq_right hp.1]

theorem clipPrecision_measurable (a : ℝ) : Measurable (clipPrecision a) := by
  unfold clipPrecision
  fun_prop

variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X

/-- The selected operator is independent of every extension of the
unaveraged score off the literal precision window. This is equality of
the whole function, hence also of all its positional derivatives. -/
theorem selectedBlock_agree_on_window (w w' : ℝ → S → X) (c a v : ℝ) (χ : ℝ → ℝ)
    (hEq : ∀ p ∈ Icc a (a+1), w p = w' p) :
    selectedBlock w c a v χ = selectedBlock w' c a v χ := by
  funext o x
  unfold selectedBlock
  apply integral_congr_ae
  have hs : ∀ᵐ q : ℝ × X ∂(bumpLaw a χ).prod Γ, q.1 ∈ Icc a (a+1) :=
    (measurePreserving_fst (μ:=bumpLaw a χ) (ν:=Γ)).quasiMeasurePreserving.ae
      (bumpLaw_supported a χ)
  filter_upwards [hs] with q hq
  unfold retainedBlock
  rw [hEq q.1 hq]

theorem selectedBlock_clip (w : ℝ → S → X) (c a v : ℝ) (χ : ℝ → ℝ) :
    selectedBlock (fun p => w (clipPrecision a p)) c a v χ = selectedBlock w c a v χ :=
  selectedBlock_agree_on_window _ _ c a v χ
    (fun _ hp => congrArg w (clipPrecision_eq hp))

end
end ColdStartV13.VisitActualClockWindowSupport

