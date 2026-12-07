use clank_exec::EvalError;
use clank_spec::OutOfMemory;
use clank_store::StorageError;
use std::fmt;

/// Every error the engine reports.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// SQL text could not be parsed.
    Parse(String),
    /// Valid SQL that this engine does not implement.
    Unsupported(String),
    /// Unknown or ambiguous name, wrong arity, static type error, ...
    Bind(String),
    /// Runtime expression error (overflow, division by zero, type mismatch).
    Eval(EvalError),
    /// NOT NULL / PRIMARY KEY / column type violation.
    Constraint(String),
    /// Serialization failure: the transaction was aborted and may be retried.
    Conflict,
    /// Transaction-control misuse (COMMIT without BEGIN, ...).
    Txn(String),
    /// I/O failure. After a failed log write the database is poisoned.
    Io(String),
    /// On-disk state failed validation: during recovery, or when a page was
    /// read ([`PAGE_CORRUPT`]).
    Corrupt(String),
    /// The database has been closed.
    Closed,
    /// An allocation would exceed the memory budget. The database stays
    /// usable.
    OutOfMemory,
}

pub type Result<T> = std::result::Result<T, Error>;

/// The message of [`Error::Corrupt`] for a page that failed validation: the
/// page cache read bytes other than the ones it wrote.
pub const PAGE_CORRUPT: &str = "storage page failed validation";

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Parse(m) => write!(f, "parse error: {m}"),
            Error::Unsupported(m) => write!(f, "unsupported: {m}"),
            Error::Bind(m) => write!(f, "{m}"),
            Error::Eval(e) => write!(f, "{e}"),
            Error::Constraint(m) => write!(f, "constraint violation: {m}"),
            Error::Conflict => write!(f, "transaction aborted: serialization conflict (retry)"),
            Error::Txn(m) => write!(f, "{m}"),
            Error::Io(m) => write!(f, "I/O error: {m}"),
            Error::Corrupt(m) => write!(f, "corrupt database: {m}"),
            Error::Closed => write!(f, "database is closed"),
            Error::OutOfMemory => write!(f, "out of memory: the memory limit was reached"),
        }
    }
}

impl std::error::Error for Error {}

impl From<std::io::Error> for Error {
    fn from(e: std::io::Error) -> Self {
        Error::Io(e.to_string())
    }
}

impl From<StorageError> for Error {
    fn from(e: StorageError) -> Self {
        match e {
            StorageError::OutOfMemory => Error::OutOfMemory,
            StorageError::Io => Error::Io("storage page I/O failed".into()),
            StorageError::Corrupt => Error::Corrupt(PAGE_CORRUPT.into()),
        }
    }
}

impl From<OutOfMemory> for Error {
    fn from(_: OutOfMemory) -> Self {
        Error::OutOfMemory
    }
}

impl From<EvalError> for Error {
    fn from(e: EvalError) -> Self {
        match e {
            EvalError::OutOfMemory => Error::OutOfMemory,
            e => Error::Eval(e),
        }
    }
}
