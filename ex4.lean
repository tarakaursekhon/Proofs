open list
set_option pp.structure_projections false
variables {A B C : Type}
namespace revDefn


def snoc : list A → A → list A
| [] a := [a]
| (a :: as) b := a :: (snoc as b)

def rev : list A → list A 
| [] := []
| (a :: as) := snoc (rev as) a


def revaux : list A → list A → list A
| [] bs := bs
| (a :: as) bs := revaux as (a :: bs)

def fastrev (l : list A) : list A
  := revaux l []

#reduce fastrev [1,2,3]


end revDefn

namespace ex07
open revDefn


open list

example : ∀ a : A, ∀ as : list A, 
    a :: as ≠ [] :=
begin
  assume a as h,
  contradiction,
end

example : ∀ a b : A, ∀ as bs : list A,
  a :: as = b :: bs → a = b ∧ as = bs :=
begin
  assume a b as bs h,
  constructor,
  injection h,
  injection h,
end

def tail : list A → list A
| [] := []
| (a :: as) := as

example : ∀ a b : A, ∀ as bs : list A,
  a :: as = b :: bs → as = bs :=
begin
  assume a b as bs h,
  apply (congr_arg tail h),
  /-
  change (tail (a :: as)) = bs,
  rewrite h,
  dsimp [tail],
  reflexivity,
  -/
end

-- a = b → f a = f n
def head : list A → A
| [] := sorry
| (a :: as) := a

example : ∀ a b : A, ∀ as bs : list A,
  a :: as = b :: bs → a = b :=
begin
  assume a b as bs h,
  injection h,
end

def append : list A → list A → list A
| [] bs := bs
| (a :: as) bs := a :: (append as bs)

local notation as ++ bs := append as bs

#eval [1,2,3]++[4,5,6]

def append' : list A → list A → list A
| as [] := as
| as (b :: bs) := b :: (append' as bs)

#eval (append' [1,2,3] [4,5,6])

open nat

def length : list A → ℕ
| []:= 0
| (a :: as) := succ (length as)

#eval (length [1,2,3])

example : ∀ as bs : list A,
  length (as ++ bs) = length as + length bs :=
begin
  sorry,
end

/-
[] ++ as = as
as ++ [] = as
(as ++ bs) ++ cs = as ++ (bs ++ cs)

as ++ bs = bs ++ as
-/

theorem lneutr : ∀ as : list A, [] ++ as = as :=
begin
  assume as,
  dsimp [(++)],
  reflexivity,
end

theorem rneutr : ∀ as : list A, as ++ [] = as :=
begin
  assume as,
  induction as with a as' ih,
  reflexivity,
  dsimp [(++)],
  rewrite ih,
end

theorem assoc : ∀ as bs cs : list A,
    (as ++ bs) ++ cs = as ++ (bs ++ cs) :=
begin
  assume as bs cs,
  induction as with a as' ih,
  dsimp [(++)],
  reflexivity,
  /-
  ((a :: as')++bs)++cs
  = (a :: (as' ++ bs))++cs
  = a :: (as' ++ bs ++ cs)
  -/
  dsimp [(++)],
  rewrite ih,
end

theorem comm : ¬ (∀ as bs : list A,
  as ++ bs = bs ++ as) :=
begin
  sorry -- left as an exercise
end

lemma revsnoc : ∀ as : list A,∀ a : A,
  rev (snoc as a) = a :: (rev as) :=
begin
  assume as a,
  induction as with b as' ih,
  dsimp [snoc,rev],
  reflexivity,
  dsimp [snoc,rev],
  rewrite ih,
  dsimp [snoc],
  reflexivity,
end

/-
end proofs from lecture
-/

lemma applem : ∀ xs ys : list A, ∀ x : A,
  append xs (x :: ys) = append (snoc xs x) ys :=
begin
  assume xs,
  induction xs with x xs' ih,
  assume ys x',
  reflexivity,
  assume ys' x,
  dsimp [snoc, append],
  rewrite ih,
end

lemma revauxlem : ∀ xs ys : list A,
  revaux xs ys = append (rev xs) ys :=
begin
  assume xs,
  induction xs with x xs' ih,
  assume ys,
  reflexivity,
  dsimp [revaux, rev],
  assume ys,
  rewrite ih,
  apply applem,
end

theorem fastrev_thm : ∀ as : list A , fastrev as = rev as :=
begin
  assume xs,
  dsimp [fastrev],
  rewrite revauxlem,
  apply rneutr,
end


end ex07