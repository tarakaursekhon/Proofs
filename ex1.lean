namespace proofs

variables P Q R : Prop


theorem q01 : P → Q → P :=
begin
  assume a b,
    exact a,
end

theorem q02 : (P → Q → R) → (P → Q) → P → R :=
begin
  assume pqr pq p,
    apply pqr,
    exact p,
    apply pq,
    exact p,
end

theorem q03 : (P → Q) → P ∧ R → Q ∧ R :=
begin
  assume pq pr,
    cases pr with p r,
    constructor,
    apply pq,
    exact p,
    exact r,
end

theorem q04 : (P → Q) → P ∨ R → Q ∨ R :=
begin
  assume pq pr,
    cases pr with p r,
    left,
    apply pq,
    exact p,
    right,
    exact r,
end

theorem q05 : P ∨ Q → R ↔ (P → R) ∧ (Q → R) :=
begin
  constructor,
  assume pqr,
    constructor,
    assume p,
      apply pqr,
      left,
      exact p,
    assume q,
      apply pqr,
      right,
      exact q,
  assume prqr pq,
    cases prqr with pr qr,
    cases pq with p q,
    apply pr,
    exact p,
    apply qr,
    exact q,
end

theorem q06 : P → ¬ ¬ P :=
begin
  assume x y,
    apply y,
    exact x,
end

theorem q07 : P ∧ true ↔ P :=
begin
  constructor,
  assume pt,
    cases pt with p t,
    exact p,
  assume p,
    constructor,
    exact p,
    constructor,
end

theorem q08 : P ∨ false ↔ P :=
begin
  constructor,
  assume pf,
    cases pf with p f,
    exact p,
    cases f,
  assume p,
    left,
    exact p,
end

theorem q09 : P ∧ false ↔ false :=
begin
  constructor,
  assume pf,
    cases pf with p f,
    apply f,
  assume false,
    constructor,
    cases false with x y,
    exact false,
end

theorem q10 : P ∨ true ↔ true :=
begin
  constructor,
  assume pt,
    cases pt with p t,
    constructor,
    constructor,
  assume t,
    right,
    constructor,
end


end proofs