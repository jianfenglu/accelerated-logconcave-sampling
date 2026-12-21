import ColdStartV13.V13SignedAngularScheduleScale
import ColdStartV13.V13SignedAngularMaterialLaw
open Set Filter InnerProductSpace
open scoped Topology
open ColdStartV13.GainPath ColdStartV13.GainFieldLipschitz
open ColdStartV13.SignedAngularScheduleScale ColdStartV13.SignedAngularMaterialLaw
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.ImplicitRowVolterra
namespace ColdStartV13.SignedAngularTangentBank
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "W" => E×E

def gainBank : Gain→L[ℝ](E→L[ℝ]W) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.inl ℝ E E) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.inr ℝ E E)

theorem gainBank_apply (h:Gain) (q:E):
    gainBank h q=(h.1 • q,h.2 • q):=by
  simp [gainBank,Prod.smul_mk]

theorem velocity_iso (r:ℝ) (h:Gain) :
    (velocityLinear (E:=E) r h)=(-r) • gainBank h :=by
  ext v <;> simp [velocityLinear,gainBank_apply,smul_smul]

theorem physical_drift (r:ℝ) (h:Gain) (q:E):
    physicalDrift r h q= -r • (gainBank h q):=by
  rw [gainBank_apply]
  simp [physicalDrift,Prod.smul_mk,smul_smul,mul_comm]

theorem tangent_variation (ψ:ℝ) (u:ℝ) :
    let c:=projIcc (0:ℝ) 1 zero_le_one
    let H:=fun s=>gainBank (E:=E) (tangent ψ (c s))
    (u∈Set.Icc (0:ℝ) (1/2) →
      HasDerivWithinAt H (gainBank (0,-2*ψ)) (Set.Icc 0 (1/2)) u) ∧
    (u∈Set.Icc (1/2:ℝ) 1 →HasDerivWithinAt H 0 (Set.Icc (1/2) 1) u) :=by
  intro c H
  constructor
  · intro hu
    have hEq:EqOn (fun u=>gainBank (E:=E) (0,(-2*ψ)*u)) H (Set.Icc 0 (1/2)):=by
      intro u hu
      let q:UnitInterval:=⟨u,⟨hu.1,hu.2.trans (by norm_num)⟩⟩
      have hq:c u=q:=projIcc_of_mem zero_le_one q.2
      change gainBank (0,(-2*ψ)*u)=gainBank (tangent ψ (c u))
      rw [hq,tangent,vertRamp,min_eq_left (by dsimp [q];linarith [hu.2])]
      congr 2
      change -2*ψ*u= -ψ*(2*u)
      ring
    have hd:HasDerivAt (fun v:ℝ=>((0:ℝ),(-2*ψ)*v)) (0,-2*ψ) u:=by
      exact (hasDerivAt_const u (0:ℝ)).prodMk (by simpa only [mul_one,id_eq] using (hasDerivAt_id u).const_mul (-2*ψ))
    exact ((gainBank (E:=E)).hasFDerivAt.comp_hasDerivAt u hd).hasDerivWithinAt.congr hEq.symm (hEq hu).symm
  · intro hu
    have hEq:EqOn (fun _=>gainBank (E:=E) (0,-ψ)) H (Set.Icc (1/2) 1):=by
      intro u hu
      let q:UnitInterval:=⟨u,⟨(by norm_num:(0:ℝ)≤1/2).trans hu.1,hu.2⟩⟩
      have hq:c u=q:=projIcc_of_mem zero_le_one q.2
      change gainBank (0,-ψ)=gainBank (tangent ψ (c u))
      rw [hq,tangent,vertRamp,min_eq_right (by dsimp [q];linarith [hu.1]),mul_one]
    exact (hasDerivWithinAt_const u _ _).congr hEq.symm (hEq hu).symm
end
end ColdStartV13.SignedAngularTangentBank
#print axioms ColdStartV13.SignedAngularTangentBank.tangent_variation

