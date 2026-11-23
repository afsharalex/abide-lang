//! Canonical exact integer values outside the compact i64 representation.
use std::{fmt, str::FromStr};

pub use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

/// A mathematical integer that cannot be represented by an i64.
/// Keeping this invariant avoids two representations of the same small value.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct LargeInt(BigInt);

impl LargeInt {
    pub fn to_smtlib(&self) -> String {
        let text = self.to_string();
        match text.strip_prefix('-') {
            Some(magnitude) => format!("(- {magnitude})"),
            None => text,
        }
    }
    pub fn as_bigint(&self) -> &BigInt {
        &self.0
    }
}

impl TryFrom<BigInt> for LargeInt {
    type Error = &'static str;
    fn try_from(value: BigInt) -> Result<Self, Self::Error> {
        if i64::try_from(&value).is_ok() {
            Err("use the compact representation for an integer within i64 range")
        } else {
            Ok(Self(value))
        }
    }
}
impl FromStr for LargeInt {
    type Err = String;
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let value = text.parse::<BigInt>().map_err(|err| err.to_string())?;
        Self::try_from(value).map_err(str::to_owned)
    }
}
impl TryFrom<String> for LargeInt {
    type Error = String;
    fn try_from(value: String) -> Result<Self, Self::Error> {
        value.parse()
    }
}
impl From<LargeInt> for String {
    fn from(value: LargeInt) -> Self {
        value.to_string()
    }
}
impl fmt::Display for LargeInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// Exact Euclidean quotient and remainder. The remainder is always nonnegative.
pub fn div_rem_euclid(
    a: &BigInt,
    b: &BigInt,
) -> Result<(BigInt, BigInt), crate::arith::IntArithError> {
    use num_bigint::Sign;
    if b.sign() == Sign::NoSign {
        return Err(crate::arith::IntArithError::DivByZero);
    }
    let mut q = a / b;
    let mut r = a % b;
    if r.sign() == Sign::Minus {
        if b.sign() == Sign::Minus {
            q += 1;
            r -= b;
        } else {
            q -= 1;
            r += b;
        }
    }
    Ok((q, r))
}

/// Decode an exact integer numeral in decimal or solver unary-minus form.
pub fn parse_solver_integer(text: &str) -> Option<BigInt> {
    let text = text.trim();
    if let Some(magnitude) = text.strip_prefix("(- ").and_then(|s| s.strip_suffix(')')) {
        let value = magnitude.trim().parse::<BigInt>().ok()?;
        (value.sign() != num_bigint::Sign::Minus).then(|| -value)
    } else {
        text.parse().ok()
    }
}
