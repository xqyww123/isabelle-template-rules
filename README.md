# Template rules

A law about a predicate, such as `additive f ⟹ f (x + y) = f x + f y`, is used one fact at a time: once
`additive triple` is proved, you want `triple (x + y) = triple x + triple y`, as a simp rule. This package makes such
theorems for you. Declare the law a *template rule* and say once how its instances are to be used (`simp`, `intro`,
…). When you then *apply the templates* to a fact, Isabelle resolves it with the *trigger premise*, by default the
first premise, of every template rule that it fits. Each result is an *instance* of the rule: it gets a name, and the
attributes of the rule are applied to it. The package is for Isabelle2026 (see [Installation](#installation)).

## An example

```isabelle
theory Example
  imports Template_Rules.Template_Rules
begin

definition additive :: "(nat ⇒ nat) ⇒ bool" where "additive f ⟷ (∀x y. f (x + y) = f x + f y)"
lemma map_add [template [simp]]: "additive f ⟹ f (x + y) = f x + f y" by (simp add: additive_def)

definition triple :: "nat ⇒ nat" where "triple n = 3 * n"
lemma tr: "additive triple" by (simp add: additive_def triple_def)
template_instantiation tr
```

`template [simp]` makes `map_add` a template rule: its first premise is its trigger premise, and `[simp]` is its
*attribute list*. The last command applies the templates to `tr` and prints the new instance:

```
theorem tr.map_add: triple (?x + ?y) = triple ?x + triple ?y
```

`tr.map_add` is an ordinary theorem and, by the list, a simp rule; the first lemma below needs it. In a proof the
attribute `apply_templates` does for a fact what the command did for `tr`; the second lemma gets `h.map_add`:

```isabelle
lemma "triple (a + b) = triple b + triple a" by simp
lemma
  assumes h [apply_templates]: "additive f"
  shows "f (a + b) = f b + f a"
  by simp
```

Without the package you would write `lemmas [simp] = map_add[OF tr]` for every law and every fact. `map_add` itself
is a poor simp rule: its left side `?f (?x + ?y)` fits every function applied to a sum, such as `Suc (a + b)`, and
at each the simplifier tries to prove that the function is additive.

## Declaring template rules

| Attribute | Meaning |
| --- | --- |
| `template` | the first premise is the trigger premise |
| `template [simp, intro]` | the same; these attributes are applied to each instance, in this order |
| `template on "mono _" [simp]` | the trigger premise is the first premise that the pattern fits |
| `template_chain …` | a chain rule, see below; pattern and list as for `template` |
| `template del` | removes every template rule of this theorem, chain rules too |

A rule has one trigger premise. Its other premises stay on the instances:

```isabelle
lemma map_le [template on "mono _"]: "x ≤ y ⟹ mono f ⟹ f x ≤ f y" by (rule monoD)
```

- In a pattern, write the variables as the lemma has them (`"mono f"`), or `_` for anything. Without `on` before it
  Isabelle says `Bad arguments for attribute "template"`.
- The attributes of the list may change the instance, as in `[template [symmetric, simp]]`. The list is tried once at
  the declaration; if an attribute fails there, the error prints the instance on which it was tried.
- Write `template` on the lemma, or with `lemmas`, as in `lemmas r1 [template] = r [of _ 1]`. A rule attribute before
  it (`[of _ 1, template]`), and `declare r [template]` inside `context … begin` or a locale, give a rule without a
  name: its instances get no names, but their attributes all the same.
- In `context assumes A begin … end` a lemma has `A` as its first premise after `end`, and the trigger premise is
  looked for in that form: without a pattern it is `A`. Write a pattern there.
- A composition law, `additive f ⟹ additive g ⟹ additive (λx. f (g x))`, is better an `intro` rule: as a template rule
  it makes one more rule of every fact, whether a goal asks for it or not.

### Chain rules

The templates are also applied to each instance of a *chain rule*. Below, `h` gives `h.additive_mono: mono f`, and
this gives `h.map_le: ?x ≤ ?y ⟹ f ?x ≤ f ?y`:

```isabelle
lemma additive_mono [template_chain]: "additive f ⟹ mono f" by (metis additive_def le_add1 le_iff_add monoI)
lemma
  assumes h [apply_templates]: "additive f"
  shows "f a ≤ f (a + b)"
  by (rule h.map_le) simp
```

With `template_chain!` the templates are applied to the rule's instance as they are to the fact itself: also by the
command `template_instantiation`, and at any limit (see [Applying templates](#applying-templates)). A name after
`template_chain` or `template_chain!` is a qualifier, a segment of the names of what comes through the rule. It tells
the instances of one law apart:

```isabelle
definition hom :: "(nat ⇒ nat ⇒ nat) ⇒ (nat ⇒ nat) ⇒ bool" where "hom g f ⟷ (∀x y. f (g x y) = g (f x) (f y))"
definition ring_map :: "(nat ⇒ nat) ⇒ bool" where "ring_map f ⟷ hom (+) f ∧ hom (*) f"

lemma hom_op [template [simp]]: "hom g f ⟹ f (g x y) = g (f x) (f y)" by (simp add: hom_def)
lemma to_add [template_chain! add]: "ring_map f ⟹ hom (+) f" by (simp add: ring_map_def)
lemma to_mult [template_chain! mult]: "ring_map f ⟹ hom (*) f" by (simp add: ring_map_def)
lemma ri: "ring_map id" by (simp add: ring_map_def hom_def)
template_instantiation ri
```

The command prints `ri.add.hom_op: id (?x + ?y) = id ?x + id ?y` and `ri.mult.hom_op: id (?x * ?y) = id ?x * id ?y`,
with `ri.to_add: hom (+) id` and `ri.to_mult: hom (*) id`.

### Taking a fact apart

A fact to which the templates are applied (the *template argument* of the messages) is first taken apart by the
*template dest rules*: `∧`, `∀`, `⟶` and `∀x∈A` are opened, and the template rules are tried at each *part*.
`template_argument_dest` adds a dest rule, `template_argument_dest del` removes one:

```isabelle
definition additives :: "(nat ⇒ nat) set" where "additives = {f. additive f}"
lemma additivesD [template_argument_dest]: "f ∈ additives ⟹ additive f" by (simp add: additives_def)
```

- A part can keep a premise: `∀i∈I. additive (F i)` gives `i ∈ I ⟹ additive (F i)`. Only a trigger premise that
  assumes this premise takes such a part, as in `(⋀i. i ∈ I ⟹ additive (F i)) ⟹ additive (λx. ∑i∈I. F i x)`.
- A trigger premise that a dest rule opens, such as `A ∧ B`, is refused as `not atomic`: state the rule about one
  part. A dest rule declared later disables the template rules whose trigger premises it opens, with a warning.
- `print_template_rules` prints the template rules, each with the attribute that declares it, and the dest rules.

## Applying templates

| Where | How |
| --- | --- |
| in a proof | `note h [apply_templates]`, `have h [apply_templates]: "…"`, `using h[apply_templates]` |
| in the statement of a lemma or the header of a context | `assumes h [apply_templates]: "…"` |
| in a theory or a context | `template_instantiation h tr` |
| in a locale | `template_instantiation (in L) h` |

The instances of the attribute end with the proof or the context. The command states its instances as lemmas of the
theory or the locale; an interpretation of the locale has them too. For a lemma of a theory or a locale use the
command, not the attribute. Search tools such as Sledgehammer find an instance where the templates were applied;
elsewhere they have the rule and the fact.

`apply_templates` takes up to three arguments, in this order: `apply_templates? (limit 300) k`.
- `?` is the form for automatic use: it is silent where no template rule applies (else a warning) and where a part
  that keeps a premise gets no instance (else the error `Conditional template instantiation is not allowed`), and it
  makes no instance in which a variable of the trigger premise stays open.
- `(limit N)` sets the limit of the fact it is written on, for that proof or context: later automatic applications to
  the fact keep to `N`. `apply_templates` written on it again without `(limit N)` returns it to the limit of the
  options (see [Limits and loops](#limits-and-loops)).
- A name takes the place of the fact's name in the names of the instances.

Write `apply_templates` on a fact given before the method, as in `using h[apply_templates] by simp`. Among the
arguments of a method (`simp add: h[apply_templates]`) Isabelle evaluates it several times.

How far chain rules are followed:
- `apply_templates`: step by step, up to the limit.
- `template_instantiation h`: through `template_chain!` only; of any other chain rule just the instance is made.
- `template_instantiation (saturated) h`: until nothing new comes. Above a count of 100000, or of `N` with
  `(saturated N)`, it is an error and nothing is made.

### Rules declared later

| The templates were applied | A rule declared later |
| --- | --- |
| by the command, in a theory or in `context begin … end` | is applied at once, without a message; also in a later theory, and where one theory imports the rule and the fact from two others |
| by the command, in a locale or in a context with `fixes` or `assumes` | is applied when the command is written again |
| by the attribute | is applied when the attribute is written on the fact again |

### Facts with a premise

A family such as `F: ⋀i. i < n ⟹ additive (F i)` is no fact about one function, and the automatic form passes it over.
Declared a chain rule, it gives the laws of `F i` for each fact `i < n` to which the templates are applied after it:

```isabelle
lemma
  assumes F [template_chain!]: "⋀i. i < n ⟹ additive (F i)" and i [apply_templates]: "i < n"
  shows "F i (a + b) = F i b + F i a"
  by simp
```

Here `i.F` is `additive (F i)` and `i.map_add` is `F i (?x + ?y) = F i ?x + F i ?y`. State the family before the facts
for its indices. A goal that has no fact for the index is not reached this way; cite the law there:

```isabelle
lemma
  assumes F: "⋀i. i < n ⟹ additive (F i)"
  shows "∀i<n. F i (a + b) = F i b + F i a"
  by (simp add: map_add[OF F])
```

### Applying them automatically

Two flags make Isabelle write `apply_templates?` for you. Both are off by default and need the patched Isabelle (see
[Installation](#installation)). Turn one on with `declare [[auto_apply_templates]]`. Neither reaches the lemmas of a
theory or the facts of a locale that is opened; use the command for those.
- `auto_apply_templates`: at every fact that a proof or the header of a context states, notes or uses.
- `auto_apply_templates_at_context`: at the assumptions in the header of `context … begin`.

A premise of a goal or of a statement gets its instances under the name written at it: `have … if h: "additive f"`
gives `h.map_add`, as `assumes h: "additive f"` does. Without a name it gets a generated one (see below). If an
attribute at the premise changes it, as in `if h [rule_format]: "∀x. …"`, the templates are applied to the changed
theorem.

## Names of the instances

| Name | When |
| --- | --- |
| `h.t` | the fact `h`, the template rule `t` |
| `h.q.t` | the instance came through a chain rule with the qualifier `q` |
| `h.t'`, `h.t'1`, `h.t'2`, … | further instances of `t` under `h`, for example through chain rules |
| `h_2.t` | `h` has several theorems, this is the second |
| `additive_f.t` | the fact `additive f` has no name; one is made from its proposition |

- If several parts of `h` fit `t`, `h.t` has several theorems.
- Two instances of `t` under `h` that are one theorem have one name, also where they differ only in the names of their
  variables (`?H` and `?Ha`).
- The name of the rule's theory may stand before `t`: `h.Example.t`.
- An instance is named after the first fact through which it was made. A fact whose proposition was reached before
  gets no names of its own: once the templates were applied to `h: additive g`, the fact `k: mono g` has no
  `k.map_le`, because `h.map_le` is that theorem.

## Limits and loops

| Option | Default | Bounds |
| --- | --- | --- |
| `forward_app_limit` | 100 | what `apply_templates` makes from one fact by following chain rules |
| `forward_app_limit_at_context` | 500 | the same in the header of `context … begin`, on the patched Isabelle only |
| `template_argument_dest_limit` | 100 | how deep a fact is taken apart; a fact nested deeper is dropped with a warning, and no template rule is applied to it |

- The rules that fit the fact itself are applied in any case. The limit decides how far chain rules are followed.
- Each instance counts 1. Made from an instance of a chain rule that is larger than the fact, it counts 1 more for
  every 64 symbols of the difference.
- At the limit a warning says so, and what was made is kept. Raise it for one fact with `apply_templates (limit N)`.
- An instance whose term size is above 100000 is not made, at any limit; a warning names the rule.
- A chain rule that fits its own instances, such as `additive f ⟹ additive (twice f)` for a constant `twice`, is
  stopped after one round, with a warning that prints the round. Not every loop is recognised:
  `additive f ⟹ additive (λx. f (f x))` runs up to the limit in a proof, and under `(saturated)` up to the term size
  100000. Isabelle then takes minutes to print these instances: `declare [[show_results = false]]` turns the printing
  of a command off, and `(saturated N)` with a small `N` stops such a rule with an error at once.

## ML interface

In the structure `Template_Rules`, `apply_templates` and `apply_templates_query` (the form with `?`) are the
attribute, with the limit and the name as optional arguments; `is_instance` tells whether a theorem is an instance;
`add_rule` and `del_rule` declare and remove one rule. `add_rule` makes none of the checks of the attribute:

```isabelle
lemma map_double: "additive f ⟹ f (2 * x) = 2 * f x" by (simp add: additive_def mult_2)

setup ‹Context.theory_map (Template_Rules.add_rule
  {binding = Template_Rules.rule_binding @{thm map_double}, trigger = 1, chain = NONE,
    list = @{attributes [simp]}} @{thm map_double})›
```

`trigger` is the number of the trigger premise, and `chain` is `SOME {bang, qualifier}` for a chain rule. The
templates were applied to `tr` above, so it gets `tr.map_double` at once. The comments in `template_rules.ML` describe
the rest of the signature, with the interface by which another package adds steps of its own.

## Installation

The session `Template_Rules` runs on the official Isabelle2026. The two flags `auto_apply_templates…` and the option
`forward_app_limit_at_context` need a patch of Isabelle's own sources, the feature `template_rules`; without it,
turning a flag on is an error. The conda package `isabelle-template-rules` has the session and the patch:

```
conda create -n isabelle -c https://conda.qiyuan.me -c conda-forge isabelle isabelle-template-rules
```

Without the patch, register two directories as components with `isabelle components -u DIR`: this repository and
[Performant_Isabelle_ML](https://github.com/xqyww123/Performant_Isabelle_ML), which it uses. Then add
`Template_Rules` to the `sessions` of your `ROOT` entry and import `Template_Rules.Template_Rules`.

## Known limitations

- `of` and `where` in an attribute list cannot name variables of the rule. With `[template [where y = "f x"]]` an
  instance made in a proof has a stray `f x`, and on a theory the command, or the lemma that declares the rule, fails
  with `Illegal fixed variable`. Terms without them work (`where y = 1`). Otherwise instantiate first:
  `lemmas r1 [template] = r [of f x "f x" for f x]`.
- Do not use the command at an assumption of its own context: after `end` that instance is the template rule again,
  `additive ?f ⟹ ?f (?x + ?y) = …`, with the attributes of the list, and a term in the list keeps the context's own
  variable. Write `apply_templates` in the header instead.
- Write `template_instantiation` in the locale where the fact lives. After the command at an interpreted fact `i.h` on
  the theory, the command at `h` in the locale fails with `Duplicate fact declaration`. To hand an interpreted fact
  over on the theory, state it under a name of its own first (`lemmas ih = i.h`).

## Sources

The Isabelle sources a version of this package was made from, with this feature and the ones it is built on, are a tag
of [isabelle-patched](https://github.com/xqyww123/isabelle-patched) named `<Isabelle release>/template_rules/<m>`,
where `<m>` is the last number of the package's version: version `2026.0.1` was made from
`Isabelle2026/template_rules/1`.
