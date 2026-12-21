import ColdStartV13.VisitTerminalComplementLift
import ColdStartV13.VisitTerminalBetaRowNormal

namespace ColdStartV13.VisitTerminalBetaFlatWeakFrame
open Real ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalComplementLift (vec lift lift_inner)
open ColdStartV13.VisitTerminalReadGeometry (ip2)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath betaSpeed)
open ColdStartV13.VisitTerminalBetaReadVelocity (row)
noncomputable section
variable {I J Y : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev Tape (Y I J : Type*) [Fintype I] [Fintype J] := (Y×vec (I×J))×vec J
abbrev Obs (Y J : Type*) [Fintype J] := (Y×vec J)×vec J

def line (a : vec I×ℝ) : Tape Y I J→L[ℝ]vec J :=
  (lift a.1).adjoint.comp ((snd ℝ _ _).comp (fst ℝ _ _)) + a.2 • snd ℝ _ _

def dir (a : vec I×ℝ) (u : vec J) : Tape Y I J :=
  ((0,lift a.1 u),a.2 • u)

def read (n : vec I) (a : vec I×ℝ) : Tape Y I J→L[ℝ]Obs Y J :=
  (((fst ℝ Y (vec (I×J))).prod ((lift n).adjoint.comp (snd ℝ _ _))).comp
    (fst ℝ _ _)).prod (line a)

theorem line_apply (a : vec I×ℝ) (x : Tape Y I J) :
    line a x=(lift a.1).adjoint x.1.2+a.2 • x.2 := rfl

theorem read_apply (n : vec I) (a : vec I×ℝ) (x : Tape Y I J) :
    read n a x=((x.1.1,(lift n).adjoint x.1.2),line a x) := rfl

theorem adjoint_lift (v w : vec I) (u : vec J) :
    (lift (J:=J) v).adjoint (lift w u)=inner ℝ v w • u := by
  apply ext_inner_left ℝ
  intro q
  rw [(lift (J:=J) v).adjoint_inner_right,lift_inner,real_inner_smul_right]

theorem line_dir (a v : vec I×ℝ) (q : vec J) :
    line (Y:=Y) a (dir v q)=ip2 a v • q := by
  rw [line_apply]
  change (lift a.1).adjoint (lift v.1 q)+a.2 • (v.2 • q)=_
  rw [adjoint_lift,smul_smul]
  exact (add_smul _ _ _).symm

/-- The exact moving row in the *flattened* original native old Haar
coordinates annihilates the physical β tangent. This is the same
linear observation as the normalized law, not an operator-array
version with an independently imported old density. -/
theorem tangent (n e d₀ : vec I) {b : ℝ}
    (he : inner ℝ e n=0) (hd : inner ℝ d₀ n=0)
    (hv : 0<1-inner ℝ (row e d₀ b) (row e d₀ b)) (q : vec J) :
    read (Y:=Y) n (betaPath e d₀ b) (dir (betaSpeed e d₀ b) q)=0 := by
  let a := betaPath e d₀ b
  let v := betaSpeed e d₀ b
  obtain ⟨_,_,hvN,hva⟩ := VisitTerminalBetaRowNormal.unit_tangent e d₀ n he hd hv
  have hN : inner ℝ n v.1=0 := by
    rw [real_inner_comm v.1 n]
    change ip2 v (n,0)=0 at hvN
    simpa only [ip2,mul_zero,add_zero] using hvN
  have ha : ip2 a v=0 := by
    change ip2 v a=0 at hva
    change inner ℝ a.1 v.1+a.2*v.2=0
    rw [real_inner_comm v.1 a.1,mul_comm a.2 v.2]
    exact hva
  rw [read_apply,line_dir,ha,zero_smul]
  change ((0,(lift n).adjoint (lift v.1 q)),(0:vec J))=_
  rw [adjoint_lift,hN,zero_smul]
  rfl

end
end ColdStartV13.VisitTerminalBetaFlatWeakFrame
#print axioms ColdStartV13.VisitTerminalBetaFlatWeakFrame.tangent
