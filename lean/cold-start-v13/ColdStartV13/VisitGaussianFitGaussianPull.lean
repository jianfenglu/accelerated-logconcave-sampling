import ColdStartV13.VisitGaussianAnalyticStencil
import ColdStartV13.VisitGaussianInitialSignedDonor
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularVelocityGaussian

open ColdStartV13.GaussianSobolev ColdStartV13.VisitGaussianClockPairLaw
open ColdStartV13.VisitGaussianActualSpareRead ColdStartV13.V13GainPhysicalRows ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitGaussianFixedCenter
namespace ColdStartV13.VisitGaussianCanonicalAngularPull
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "X"=>GainInput (J:=Bool) (ι:=ι)
local notation "Path"=>C(Set.Icc (0:ℝ) 1,E)

/- Coordinate projection and exact product-standard-Gaussian tape pull.
This does not double-count d in the derivative itself. -/
theorem column (K:W→E) (hK:MemLp K 2 (gaussian (Bool×ι)))
    (B:ℝ) (hB:(∫w,‖K w‖^2 ∂gaussian (Bool×ι))≤B) (i:ι):
    let D:=fun z:E×E=>K (join z) i
    MemLp D 2 ((stdGaussian E).prod (stdGaussian E)) ∧
    (∫z,(D z)^2 ∂((stdGaussian E).prod (stdGaussian E)))≤B:=by
  intro D
  let p:E→L[ℝ]ℝ:=PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) i
  have hp:MemLp (fun w=>K w i) 2 (gaussian (Bool×ι)):=p.comp_memLp' hK
  have hP:MemLp D 2 ((stdGaussian E).prod (stdGaussian E)):=hp.comp_measurePreserving join_pres
  have H:Integrable (fun w=>(K w i)^2) (gaussian (Bool×ι)):=hp.integrable_sq
  have hm: AEStronglyMeasurable (fun w=>(K w i)^2) (((stdGaussian E).prod (stdGaussian E)).map (join (ι:=ι))):=by
    rw [join_pres.map_eq]
    exact H.aestronglyMeasurable
  have hh:=integral_map (join_pres (ι:=ι)).aemeasurable hm
  rw [join_pres.map_eq] at hh
  have hNorm:Integrable (fun w=>‖K w‖^2) (gaussian (Bool×ι)):=hK.integrable_norm_pow' (p:=2)
  refine ⟨hP,hh.symm.le.trans ((integral_mono H hNorm ?_).trans hB)⟩
  intro w
  have hi:=PiLp.norm_apply_le (p:=2) (K w) i
  rw [Real.norm_eq_abs] at hi
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2

theorem attach (Q:ℝ×X→Path) (x:E) (i:ι) (z:ℝ) (n:ℕ) (B:ℝ)
    (hK:let K:=fun w:W=>iteratedDeriv n (fun s=>Q (s,includeBlock none x+twoBlocks w) ⟨1,by norm_num⟩) z
       MemLp K 2 (gaussian (Bool×ι)) ∧ (∫w,‖K w‖^2 ∂gaussian (Bool×ι))≤B):
    let D:=fun v:E×E=>iteratedDeriv n (fun s=>Q (s,packed x v.1 v.2) ⟨1,by norm_num⟩) z i
    MemLp D 2 ((stdGaussian E).prod (stdGaussian E)) ∧
    (∫v,(D v)^2 ∂((stdGaussian E).prod (stdGaussian E)))≤B:=by
  intro D
  let K:=fun w:W=>iteratedDeriv n (fun s=>Q (s,includeBlock none x+twoBlocks w) ⟨1,by norm_num⟩) z
  have h:=column K hK.1 B hK.2 i
  have e:(fun v:E×E=>K (join v) i)=D:=by
    funext v
    simp only [K,D,packed_join]
  exact e ▸ h
end
end ColdStartV13.VisitGaussianCanonicalAngularPull
#print axioms ColdStartV13.VisitGaussianCanonicalAngularPull.column
#print axioms ColdStartV13.VisitGaussianCanonicalAngularPull.attach

