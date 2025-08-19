namespace ex08

open list
set_option pp.structure_projections false
variables {A B C : Type}


def snoc : list A → A → list A
| [] a := [a]
| (a :: as) b := a :: (snoc as b)

def rev : list A → list A
| [] := []
| (a :: as) := snoc (rev as) a


inductive Insert : A → list A → list A → Prop
| ins_hd : ∀ a:A, ∀ as : list A,Insert a as (a :: as)
| ins_tl : ∀ a b:A, ∀ as as': list A, Insert a as as' 
        → Insert a (b :: as) (b :: as')

inductive Perm : list A → list A → Prop 
| perm_nil : Perm [] []
| perm_cons : ∀ a : A, ∀ as bs bs' : list A,Perm as bs 
      → Insert a bs bs' → Perm (a :: as) bs'

open Insert
open Perm

lemma snoclem : ∀ x : A, ∀ xs : list A,
  Insert x (xs) (snoc (xs) x) :=
begin
  assume x xs,
  induction xs with x xs' ih,
  dsimp [snoc],
  apply ins_hd,
  dsimp [snoc],
  apply ins_tl,
  assumption,
end

theorem perm_rev : ∀ as : list A, Perm as (rev as) :=
begin
  assume xs,
  induction xs with x xs' ih,
  dsimp [rev],
  apply perm_nil,
  apply perm_cons,
  assumption,
  dsimp [rev],
  apply snoclem,
end


end ex08