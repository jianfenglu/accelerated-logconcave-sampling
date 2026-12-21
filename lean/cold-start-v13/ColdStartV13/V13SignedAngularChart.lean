import Mathlib.Analysis.SpecialFunctions.Sqrt
import ColdStartV13.V13AngularLocalIFT
import ColdStartV13.V13AngularPositivePaths
import Mathlib.Topology.ContinuousMap.Algebra

open Filter Function Set
open scoped Topology ContDiff

namespace ColdStartV13.SignedAngularChart
noncomputable section

variable {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace E]

local notation "Path" => C(Ω,E)
local notation "KOp" => Path →L[ℝ] Path

private def pack : (C(Ω,ℝ) × Path) →L[ℝ] C(Ω,ℝ × E) :=
  LinearMap.mkContinuous
    { toFun := fun p => p.1.prodMk p.2
      map_add' := fun _ _ => ContinuousMap.ext (fun _ => rfl)
      map_smul' := fun _ _ => ContinuousMap.ext (fun _ => rfl) }
    1 (fun p => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg p)).mpr (fun s =>
        max_le ((p.1.norm_coe_le_norm s).trans (le_max_left ..))
          ((p.2.norm_coe_le_norm s).trans (le_max_right ..))))

def signedAngle (ψ z : ℝ) := ψ*(1/2-z)

def radicand (t θ : ℝ) (horizontal vertical : C(Ω,ℝ)) : C(Ω,ℝ) :=
  1 - (t • horizontal)^2 - (θ • vertical)^2

set_option maxHeartbeats 700000 in
/-- The normalized two-leg compact center chart. The output ramps are
included in the two fixed prefix integrators H and V. Their coefficients
are the exact signed-kernel products. H includes the fixed horizontal factor t². -/
theorem signed_center_contDiffAt (n : ℕ) (hn : n ≠ 0)
    (G : ℝ×E→E) (hG : ContDiffOn ℝ n G (Ioi 0 ×ˢ univ))
    {r t ψ z₀ : ℝ} (hr : 0<r) (hdisk : t^2 + (signedAngle ψ z₀)^2 < 1)
    (h v : C(Ω,ℝ)) (hh : ∀ u, |h u| ≤ 1) (hv : ∀ u, |v u| ≤ 1)
    (H V : KOp) (d₀ d₁ : Path) (Y : ℝ → Path)
    (Q : ℝ × Path → Path)
    (hQ : ∀ᶠ z in 𝓝 z₀, ∀ y u,
      Q (z,y) u = G (r * Real.sqrt (radicand t (signedAngle ψ z) h v u), y u))
    {k : ℝ → NNReal}
    (hc : ∀ᶠ z in 𝓝 z₀, ContractingWith (k z) (fun y =>
      d₀ + signedAngle ψ z • d₁ + (H + (signedAngle ψ z)^2 • V) (Q (z,y))))
    (he : ∀ᶠ z in 𝓝 z₀,
      Y z = d₀ + signedAngle ψ z • d₁ + (H + (signedAngle ψ z)^2 • V) (Q (z,Y z))) :
    ContDiffAt ℝ n Y z₀ ∧ ContDiffAt ℝ n (fun z => Q (z,Y z)) z₀ := by
  let R := fun z => radicand t (signedAngle ψ z) h v
  let P : ℝ×Path → C(Ω,ℝ×E) := fun p => pack (R p.1,p.2)
  have hR : ContDiff ℝ n R := by unfold R radicand signedAngle; fun_prop
  have hP : ContDiff ℝ n P := by
    have hk : ContDiff ℝ n (pack : (C(Ω,ℝ) × Path) →L[ℝ] C(Ω,ℝ × E)) :=
      ContinuousLinearMap.contDiff _
    exact hk.comp ((hR.comp contDiff_fst).prodMk contDiff_snd)
  let m := 1 - t^2 - (signedAngle ψ z₀)^2
  have hm : 0 < m := by dsimp [m]; linarith
  have hmP (u : Ω) : m ≤ (P (z₀,Y z₀) u).1 := by
    have hh₂ : (h u)^2 ≤ 1 := by nlinarith [(abs_le.mp (hh u)).1,(abs_le.mp (hh u)).2]
    have hv₂ : (v u)^2 ≤ 1 := by nlinarith [(abs_le.mp (hv u)).1,(abs_le.mp (hv u)).2]
    change m ≤ R z₀ u
    simp only [R,radicand,ContinuousMap.sub_apply,ContinuousMap.one_apply,
      ContinuousMap.pow_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_pow]
    dsimp [m]
    nlinarith [mul_le_mul_of_nonneg_left hh₂ (sq_nonneg t),
      mul_le_mul_of_nonneg_left hv₂ (sq_nonneg (signedAngle ψ z₀))]
  let F := fun p : ℝ × E => G (r * Real.sqrt p.1,p.2)
  have hF : ContDiffOn ℝ n F (Ioi 0 ×ˢ (univ : Set E)) := by
    apply hG.comp
    · have hp : ContDiffOn ℝ n (@Prod.fst ℝ E) (Ioi 0 ×ˢ (univ : Set E)) :=
          contDiff_fst.contDiffOn
      have hsqrt := hp.sqrt (fun p hmem => (show 0 < p.1 from hmem.1).ne')
      exact (contDiffOn_const.mul hsqrt).prodMk contDiff_snd.contDiffOn
    · exact fun p hp => ⟨mul_pos hr (Real.sqrt_pos.mpr hp.1),mem_univ _⟩
  have hQ' : ∀ᶠ p in 𝓝 (z₀,Y z₀), ∀ u, Q p u = F (P p u) := by
    filter_upwards [continuous_fst.continuousAt.eventually hQ] with p hp
    exact hp p.2
  have hQC := AngularPositivePaths.positive_path_contDiffAt n hF hP.contDiffAt hm hmP hQ'
  let K : ℝ×Path → KOp := fun p => H + (signedAngle ψ p.1)^2 • V
  let D : ℝ×Path → Path := fun p => d₀ + signedAngle ψ p.1 • d₁
  have hK : ContDiff ℝ n K := by unfold K signedAngle; fun_prop
  have hD : ContDiff ℝ n D := by unfold D signedAngle; fun_prop
  let B : ℝ × Path → Path := fun p => D p + K p (Q p)
  have hB : ContDiffAt ℝ n B (z₀,Y z₀) :=
    hD.contDiffAt.add (hK.contDiffAt.clm_apply hQC)
  have hnn : (n:ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have hY : ContDiffAt ℝ n Y z₀ :=
    AngularLocalIFT.local_exact_branch_contDiffAt (F := B) hnn hc
      (he.mono fun _ h => h.symm) hB
  exact ⟨hY,hQC.comp z₀ (contDiffAt_id.prodMk hY)⟩

end
end ColdStartV13.SignedAngularChart
