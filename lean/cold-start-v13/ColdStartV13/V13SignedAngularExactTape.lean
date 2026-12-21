import ColdStartV13.V13SignedAngularDerivativeTree
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Ring.Defs
open ColdStartV13.SignedAngularDerivativeTree
namespace ColdStartV13.SignedAngularExactTape
noncomputable section

/-- The adjGradDiv node records the opposite Gaussian row/column
orientation of the transpose coefficient. It is not the ordinary
gradient-divergence applied to a transposed matrix with the old slots. -/
inductive Expr (A:Type*) where
 | atom : A→Expr A
 | product : Expr A→Expr A→Expr A
 | integral : Expr A→Expr A
 | gradDiv : Expr A→Expr A
 | adjGradDiv : Expr A→Expr A

variable {A R:Type*} [NonUnitalSemiring R]

def erase : Expr A→Tree A
 | .atom a=>.atom a
 | .product p q=>.product (erase p) (erase q)
 | .integral p=>.integrate (erase p)
 | .gradDiv p=>.gradDiv (erase p)
 | .adjGradDiv p=>.gradDiv (erase p)

def diff (op:A→List (Expr A)) : Expr A→List (Expr A)
 | .atom a=>op a
 | .product p q=>((diff op p).map (fun t=>Expr.product t q))++
                 ((diff op q).map (fun t=>Expr.product p t))
 | .integral p=>(diff op p).map Expr.integral
 | .gradDiv p=>(diff op p).map Expr.gradDiv
 | .adjGradDiv p=>(diff op p).map Expr.adjGradDiv

def eval (a:A→R) (I G H:R→+R) : Expr A→R
 | .atom b=>a b
 | .product p q=>eval a I G H p * eval a I G H q
 | .integral p=>I (eval a I G H p)
 | .gradDiv p=>G (eval a I G H p)
 | .adjGradDiv p=>H (eval a I G H p)

theorem erase_diff (op:A→List (Expr A)) (e:Expr A):
    (diff op e).map erase=differentiate (fun a=>(op a).map erase) (erase e):=by
  induction e with
  | atom a=>rfl
  | product p q ip iq=>
    simp only [diff,erase,differentiate,List.map_append,←ip,←iq,List.map_map]
    rfl
  | integral p ih=>simp only [diff,erase,differentiate,←ih,List.map_map];rfl
  | gradDiv p ih=>simp only [diff,erase,differentiate,←ih,List.map_map];rfl
  | adjGradDiv p ih=>simp only [diff,erase,differentiate,←ih,List.map_map];rfl

theorem exact_diff (op:A→List (Expr A)) (a:A→R) (I G H D:R→+R)
    (ha:∀b,D (a b)=((op b).map (eval a I G H)).sum)
    (hp:∀x y,D (x*y)=D x*y+x*D y)
    (hI:∀x,D (I x)=I (D x))
    (hG:∀x,D (G x)=G (D x))
    (hH:∀x,D (H x)=H (D x)) (e:Expr A):
    D (eval a I G H e)=((diff op e).map (eval a I G H)).sum:=by
  induction e with
  | atom b=>exact ha b
  | product p q ip iq=>
    simp only [diff,eval,List.map_append,List.map_map,List.sum_append,Function.comp_def,
      ←List.sum_map_mul_right,←List.sum_map_mul_left,hp,ip,iq]
  | integral p ih=>
    simp only [diff,eval,List.map_map,Function.comp_def,hI,ih, map_list_sum]
  | gradDiv p ih=>
    simp only [diff,eval,List.map_map,Function.comp_def,hG,ih, map_list_sum]
  | adjGradDiv p ih=>
    simp only [diff,eval,List.map_map,Function.comp_def,hH,ih, map_list_sum]

def iterated (op:A→List (Expr A)) (xs:List (Expr A)) : ℕ→List (Expr A)
 | 0=>xs
 | k+1=>(iterated op xs k).flatMap (diff op)

def iterate (D:R→+R) : ℕ→R→R
 | 0=>id
 | k+1=>fun x=>D (iterate D k x)

theorem list_flatMap_sum {B C:Type*} (f:B→List C) (g:C→R) (l:List B):
    ((l.flatMap f).map g).sum=(l.map (fun x=>((f x).map g).sum)).sum:=by
  induction l with
  | nil=>rfl
  | cons x l ih=>simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

/-- The higher exact angular expansion is now an equality of evaluable
parenthesized expressions, not merely a count of symbolic terms. -/
theorem exact_iterated (op:A→List (Expr A)) (a:A→R) (I G H D:R→+R)
    (ha:∀b,D (a b)=((op b).map (eval a I G H)).sum)
    (hp:∀x y,D (x*y)=D x*y+x*D y)
    (hI:∀x,D (I x)=I (D x))
    (hG:∀x,D (G x)=G (D x))
    (hH:∀x,D (H x)=H (D x)) (e:List (Expr A)) (k:ℕ):
    iterate D k (e.map (eval a I G H)).sum =
       ((iterated op e k).map (eval a I G H)).sum:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [iterate]
    rw [ih,map_list_sum,iterated,list_flatMap_sum]
    simp only [List.map_map,Function.comp_def,exact_diff op a I G H D ha hp hI hG hH]

end
end ColdStartV13.SignedAngularExactTape
#print axioms ColdStartV13.SignedAngularExactTape.erase_diff
#print axioms ColdStartV13.SignedAngularExactTape.exact_iterated
