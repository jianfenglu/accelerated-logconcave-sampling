import ColdStartV13.VisitTerminalPaddedSpareBound
import ColdStartV13.VisitTerminalComplementLift
import ColdStartV13.StandardAxiomAudit

/-! The inherited column, prior to restricting to the D1 fibre, is
L_p e, NOT the unit-normalized β^{-1} L_p e. The coefficient paired
with that normalized observed row is exactly β zβ. -/
namespace ColdStartV13.V0903QuantitativeRotation
open Real ContinuousLinearMap WithLp
open VisitTerminalPaddedFrame
open VisitTerminalRankLift (gain rank L rk)
open VisitTerminalSpareRotation (u v r numeric)
open VisitSubarrayCoordinates (spareCompletion)
open VisitSparePhysical (spareGain observedColumn scaledSpare)
open VisitTerminalComplementLift (vec lift twoLift)
noncomputable section
variable {m : ℕ}
def upperColumn (η:Fin m→ℝ)(σ:ℝ) : C m :=
  act η+((σ-1)*rho η) • sp m
def rotateColumn (a b:ℝ)(x:C m) : C m :=
  x+((a-1)*(inner ℝ (sp m) x)+b*(inner ℝ (gs m) x)) • sp m+
    (b*(inner ℝ (sp m) x)-(a+1)*(inner ℝ (gs m) x)) • gs m

theorem padded (η:Fin m→ℝ){β:ℝ}(hβ:β≠0) :
    let e:=spareCompletion η
    let σ:=spareGain e (Fin.last m) β
    let b:=observedColumn e (Fin.last m) β
    upperColumn η σ=WithLp.toLp 2 (fun j:Option (Fin (m+1))=>j.elim 0 (fun i=>β*b i)) := by
  intro e σ b
  apply PiLp.ext;intro j
  rcases j with _|i
  · change (0:ℝ)+((σ-1)*rho η)*(sp m none)=0
    rw [show sp m none=0 from by simp [sp,ax]]
    ring
  · change e i+((σ-1)*rho η)*(sp m (some i))=β*(scaledSpare e (Fin.last m) σ i/β)
    by_cases h:i=Fin.last m
    · subst i
      rw [show sp m (some (Fin.last m))=1 from by simp [sp,ax],scaledSpare,ite_eq_left rfl]
      change rho η+((σ-1)*rho η)*1=β*(σ*rho η/β)
      field_simp
      ring
    · rw [show sp m (some i)=0 from by simp [sp,ax,h],
        scaledSpare,ite_eq_right h]
      field_simp
      ring

theorem actual (η:Fin m→ℝ)(i:Fin m)(hm:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p) :
    let ρ:=rho η
    let δ:=ρ⁻¹
    let σ:=spareGain (spareCompletion η) (Fin.last m) (gain p)
    let a:=u p δ/r p δ
    let b:=v p δ/r p δ
    rotateColumn a b (upperColumn η σ)=L (ldir η) p (δ^2) (act η) :=by
  intro ρ δ σ a b
  obtain ⟨_,_,he,_,_,_,_,hδ⟩:=dirs η i hm
  have hr:r p δ=σ:=(VisitTerminalPaddedSpareBound.amplitude η i hm hp).1
  have hρ:ρ≠0:=(rho_price η hm).1.ne'
  have hr':r p δ≠0:=((numeric (by dsimp [δ,ρ];linarith only [hδ,hp] : δ^2<p)).1.2.1).ne'
  have hs : inner ℝ (sp m) (upperColumn η σ)=σ*ρ := by
    rw [upperColumn,inner_add_right,real_inner_smul_right,show inner ℝ (sp m) (act η)=ρ from axread _ _]
    simp only [sp,axes,ite_true,mul_one]
    ring
  have hg : inner ℝ (gs m) (upperColumn η σ)=0 := by
    rw [upperColumn,inner_add_right,real_inner_smul_right,show inner ℝ (gs m) (act η)=0 from axread _ _]
    simp [gs,sp,axes]
  have ha : a*σ=u p δ := by rw [←hr];exact div_mul_cancel₀ _ hr'
  have hb : b*σ=v p δ := by rw [←hr];exact div_mul_cancel₀ _ hr'
  have hδρ : δ*ρ=1 := inv_mul_cancel₀ hρ
  have h₁ : ((σ-1)*ρ)+((a-1)*(σ*ρ))=rk p (δ^2)*δ := by
    calc
      _ = (a*σ)*ρ-ρ := by ring
      _ = rk p (δ^2)*δ*(δ*ρ) := by rw [ha,u];ring
      _ = _ := by rw [hδρ,mul_one]
  have h₂ : b*(σ*ρ)= -(rk p (δ^2)) := by
    rw [←mul_assoc,hb,v,mul_assoc,hδρ,mul_one]
  rw [rotateColumn,hs,hg,mul_zero,mul_zero,add_zero,sub_zero,h₂,L,rank,he,mul_one,ldir,
    smul_sub,smul_smul,upperColumn]
  calc
    _ = act η + ((((σ-1)*ρ)+((a-1)*(σ*ρ))) • sp m) + (-rk p (δ^2)) • gs m := by
      rw [add_smul];abel
    _ = _ := by rw [h₁,neg_smul];abel

theorem retained {d:ℕ} (n col : C m)(p : ℝ)(hp : gain p≠0)(z : vec (Fin d)) :
    let b := (gain p)⁻¹ • col
    twoLift n b (toLp 2 ((0:vec (Fin d)),(gain p) • z))=lift col z := by
  intro b
  change lift n (0:vec (Fin d))+lift b ((gain p) • z)=_
  rw [map_zero,zero_add]
  apply PiLp.ext;intro j
  change (((gain p)⁻¹*col j.1)*((gain p)*z j.2))=col j.1*z j.2
  field_simp
end
end ColdStartV13.V0903QuantitativeRotation
#assert_standard_axioms ColdStartV13.V0903QuantitativeRotation.padded
#assert_standard_axioms ColdStartV13.V0903QuantitativeRotation.actual
#assert_standard_axioms ColdStartV13.V0903QuantitativeRotation.retained
