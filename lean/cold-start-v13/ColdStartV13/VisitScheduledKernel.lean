import ColdStartV13.VisitLocalKernel
import ColdStartV13.VisitQueryBudget

/-!
# Actual scheduled internal-node preparation

Relates the per-node numerical result to the real live configurations
and reference-return list of the controller. This is not a total cost
theorem for the outer stochastic algorithm.
-/

namespace ColdStartV13.VisitScheduledKernel

open VisitController VisitStorageBridge VisitLocalKernel Precision

noncomputable section

theorem live_scope_bound {A K s d k : ℕ} {cfg : Config (s*A) d}
    (h : Live A K s d k cfg) (P : VisitValidity.Parameters A K s 112) (hA : 18 ≤ A) :
    cfg.scope.length ≤ k+1 := by
  induction h with
  | root task X Z i => simp [initialCfg, initialScope]
  | reference prev _ hcall _ ih =>
    have hready := prev.ready P hA
    rw [(referCfg_good hready.good hcall).2]
    omega
  | output _ _ _ _ _ ih =>
    simp only [outputCfg, List.length_append, List.length_singleton]
    omega

def runningRefs {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d)
    (noise : Noise p d) (fuel : ℕ) (cfg : Config p d) : List (ℝ × Result d) :=
  (activeRefs cfg.row).map fun aw =>
    (aw.2, ((referCfg cfg aw.1).map fun x => visit q L gradient noise fuel x).getD (bad d))

theorem runningRefs_length {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d)
    (noise : Noise p d) (fuel : ℕ) (cfg : Config p d) :
    (runningRefs q L gradient noise fuel cfg).length = (activeRefs cfg.row).length := by
  simp [runningRefs]

def actualPrepare {A K s d : ℕ} (depth : ℕ) (gradient : Vec d → Vec d)
    (noise : Noise (s*A) d) (cfg : Config (s*A) d) :=
  let q₀ := q A K
  let L := bits A K s
  let fuel := K/2-(depth+2)
  prepareRun q₀ L (ForceTree.noiseVariance (outputWeight (s*A)) fuel) cfg
    (runningRefs q₀ L gradient noise fuel cfg) (noise cfg.path .shift) (readGain noise cfg)

theorem actualPrepare_cost {A K s d depth : ℕ} {cfg : Config (s*A) d}
    (h : Live A K s d depth cfg) (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s)
    (hcut : A^2 ≤ K) (hd : 1 ≤ d) (hdepth : depth+1 < K/2)
    (gradient : Vec d → Vec d) (noise : Noise (s*A) d) :
    (actualPrepare depth gradient noise cfg (A:=A) (K:=K)).tape.length ≤ d*(n A K)^6 := by
  have P := VisitCoefficients.fixed_parameters hA hK hdy hcut
  have hg := (h.ready P (by omega)).good
  have hScope := live_scope_bound h P (by omega)
  have hSize : cfg.scope.length ≤ ((2^(s*A))^4:ℕ) := by
    have hkM : K ≤ M₀ A K := Nat.le_self_pow (by omega) _
    have hmN : M₀ A K ≤ n A K := Nat.le_self_pow (by decide) _
    have hK' : cfg.scope.length ≤ K := by omega
    have ht := (hK'.trans hkM).trans hmN
    unfold n at ht
    rwa [M₀_dyadic hdy] at ht
  have hp : 4 ≤ s*A := by
    have hs := exponent_ge_four hK hdy
    exact hs.trans (Nat.le_mul_of_pos_right _ (by omega))
  unfold actualPrepare
  have hr := prepareRun_n6 (q A K) (bits A K s)
    (ForceTree.noiseVariance (outputWeight (s*A)) (K/2-(depth+2))) cfg
    (runningRefs (q A K) (bits A K s) gradient noise (K/2-(depth+2)) cfg)
    (noise cfg.path .shift) (readGain noise cfg) hp hd hg hSize (runningRefs_length ..).le
  unfold n
  rw [M₀_dyadic hdy]
  exact hr

end
end ColdStartV13.VisitScheduledKernel
