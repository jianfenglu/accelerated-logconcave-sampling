import ColdStartV13.V13SignedAngularJointTape
import ColdStartV13.V13SignedAngularPackedInverse
import ColdStartV13.V13SignedAngularAdjointRegularity
open Set Filter MeasureTheory
open scoped ContDiff Topology
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowKernelBlocks
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularAdjointRegularity
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularPackedObservation ColdStartV13.SignedAngularJointTape
namespace ColdStartV13.SignedAngularPackedTape
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "D"=>V (Option Bool×ι)
local notation "Path"=>C(UnitInterval,E)
local notation "PPath"=>C(UnitInterval,D)

def fixedLeg (j:Bool):Path→L[ℝ]PPath:=
  (mapPath (includeBlock (some j))).comp (prefixCLM (slope 1 1 j) (slope_integrable 1 1 j))

def ΦTape (r t ψ:ℝ) (Q:ℝ×D→Path) (p:ℝ×D):PPath :=
  ContinuousMap.const UnitInterval p.2 -
    r • (t • fixedLeg false (Q p)+signedAngle ψ p.1 • fixedLeg true (Q p))

theorem ΦTape_read (r t ψ:ℝ) (Q:ℝ×D→Path) (p:ℝ×D) (u:UnitInterval):
    ΦTape r t ψ Q p u=
      packL (lifted r t (signedAngle ψ p.1) ((fun q=>Q (p.1,q)) ∘ packL) u (unpackL p.2)):=by
  have he (j:Bool):prefixCLM (V13OrderedGainGeometry.slope t (signedAngle ψ p.1) j)
      (slope_integrable t (signedAngle ψ p.1) j) (mapPath (includeBlock (some j)) (Q p)) u=
      (if j then signedAngle ψ p.1 else t) • fixedLeg j (Q p) u:=by
    rw [prefix_map,prefix_factor,map_smul]
    rfl
  rw [packed_observation]
  simp only [ΦTape,ContinuousMap.sub_apply,ContinuousMap.const_apply,ContinuousMap.smul_apply,
    ContinuousMap.add_apply,he,Bool.false_eq_true,ite_false,ite_true]

theorem constPath_contDiff (n:ℕ):ContDiff ℝ n (ContinuousMap.const UnitInterval:D→PPath):=by
  have h:IsBoundedLinearMap ℝ (ContinuousMap.const UnitInterval:D→PPath):=by
    refine ⟨⟨?_,?_⟩,⟨1,zero_lt_one,?_⟩⟩
    · intro a b;ext1; rfl
    · intro a b;ext1; rfl
    · intro a
      simp only [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg a)).mpr (fun _=>le_rfl)
  exact h.contDiff

theorem ΦTape_contDiffAt (n:ℕ) (r t ψ:ℝ) (Q:ℝ×D→Path) (p:ℝ×D)
    (hQ:ContDiffAt ℝ n Q p):ContDiffAt ℝ n (ΦTape r t ψ Q) p:=by
  have h₀(j:Bool):ContDiffAt ℝ n (fun q=>fixedLeg j (Q q)) p:=by
    let L:Path→L[ℝ]PPath:=fixedLeg j
    exact L.contDiff.contDiffAt.comp p hQ
  have hθ:ContDiffAt ℝ n (fun q:ℝ×D=>signedAngle ψ q.1) p:=by unfold signedAngle;fun_prop
  exact ((constPath_contDiff (ι:=ι) n).contDiffAt.comp p contDiffAt_snd).sub
    ((((h₀ false).const_smul t).add (hθ.smul (h₀ true))).const_smul r)

end
end ColdStartV13.SignedAngularPackedTape
#print axioms ColdStartV13.SignedAngularPackedTape.ΦTape_read
#print axioms ColdStartV13.SignedAngularPackedTape.ΦTape_contDiffAt

